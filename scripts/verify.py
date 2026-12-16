#!/usr/bin/env python3
"""Build and verify the local library with Lake and the Python standard library."""

from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
PUBLIC = {
    "LeafTesting." + name
    for name in (
        "pool_lower_bound main_corollary few_marked_inputs table_exists "
        "fixed_marginal pointwise_bound joint_results block_tail_bound leaf_testing "
        "leaf_testing_via_cuts leaf_testing_via_ratio leaf_testing_via_leakage "
        "leaf_testing_via_fano"
    ).split()
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
COMMAND_MODULES = {
    "LeafTesting.Integration." + name
    for name in (
        "DPass ExponentialPass FifthPass InformationPass OnlinePass OriginAudit "
        "ProtocolPass UnifiedPass"
    ).split()
} | {"Audit.Axioms", "Audit.Dependencies"}
# Conservative lexical guard. This includes comments and strings. Lean separately
# checks transitive axioms and the required proof paths in the loaded environment.
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|sorryAx|axiom|native_decide|implemented_by|unsafe|partial|"
    r"extern|initialize|builtin_initialize|macro|syntax|elab|run_tac|"
    r"ofReduceBool|ofReduceNat|trustCompiler)\b"
)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def scan_source(module, source):
    for match in FORBIDDEN.finditer(source):
        line = source.count("\n", 0, match.start()) + 1
        raise ValueError(f"{module} line {line} contains {match.group()!r}")
    for option in re.findall(r"\bset_option\s+(\S+)", source):
        require(option in {"exponentiation.threshold", "maxRecDepth", "maxHeartbeats"},
                f"{module} has an unaudited option {option}")
    if re.search(r"\brun_cmd\b", source):
        require(module in COMMAND_MODULES, f"unaudited run_cmd in {module}")


def inventory():
    modules = set()
    for path in [ROOT / "LeafTesting.lean", *(ROOT / "LeafTesting").rglob("*.lean"),
                 *(ROOT / "Audit").rglob("*.lean")]:
        rel = path.relative_to(ROOT)
        module = ".".join(rel.with_suffix("").parts)
        scan_source(module, path.read_text(encoding="utf-8-sig"))
        if rel.parts[0] != "Audit":
            require(module not in modules, f"duplicate source module {module}")
            modules.add(module)
    require(len(modules) > 1, "missing library sources")
    return modules


def audit(name):
    result = subprocess.run(
        ["lake", "env", "lean", f"Audit/{name}.lean"], cwd=ROOT, text=True,
        encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    if result.returncode or re.search(r"\b(?:warning|error):", result.stdout):
        print(result.stdout, file=sys.stderr)
        raise ValueError(f"Audit/{name}.lean failed")
    return result.stdout.splitlines()


def check_public(lines):
    names = set()
    for line in lines:
        hit = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
        if hit:
            name, items = hit.groups()
            extra = set(items.split(", ")) - ALLOWED
            require(not extra, f"{name} uses extra axioms {extra}")
            names.add(name)
    require(names == PUBLIC, f"incomplete or unexpected public checks {names ^ PUBLIC}")


def main():
    modules = inventory()
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    check_public(audit("Main"))
    axioms = audit("Axioms")
    loaded = {line[7:] for line in axioms if line.startswith("MODULE ")}
    require("AXIOMS_OK" in axioms, "missing axiom audit result")
    require(loaded == modules, f"source and import inventories differ {loaded ^ modules}")
    deps = audit("Dependencies")
    roots = {line[6:] for line in deps if line.startswith("PROOF ")}
    require("DEPENDENCIES_OK" in deps, "missing proof audit result")
    require(roots == PUBLIC, f"proof inventory mismatch {roots ^ PUBLIC}")
    replay = subprocess.run(
        ["lake", "env", "lean", "--run", "Audit/Replay.lean", *sorted(modules)],
        cwd=ROOT, text=True, encoding="utf-8", stdout=subprocess.PIPE, check=True,
    )
    print(replay.stdout, end="")
    require(any(line.startswith(f"REPLAY\t{len(modules)}\t")
                for line in replay.stdout.splitlines()), "missing kernel replay result")
    print(f"Verified {len(modules)} modules and {len(roots)} public theorems.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"Verification failed. {error}")

