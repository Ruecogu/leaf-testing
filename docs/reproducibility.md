# Reproduce the Lean proofs

Run all commands from the root of an extracted source distribution or a checkout of the exact revision you intend to verify. No repository history, paper sources, credentials or locally built proof files are required.

## Prerequisites

Use Git, a recent Python 3 (3.10 or later), and [elan](https://github.com/leanprover/elan) with the toolchain selected by `lean-toolchain`. Alternatively place the official Lean 4.37.0 distribution's bin directory on PATH. Use a short path on Windows. The Linux CI job uses the x86-64 release tarball with an explicit SHA256. The build needs network access to the pinned public dependencies on a first run.

~~~sh
lean --version
lake --version
lake env lean --version
~~~

Expect Lean 4.37.0, revision `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`. The manifest pins Mathlib to `1d458375e60665ed99ef7c4e58146dd6ee3597f4` and records eight transitive dependencies. Keep the manifest intact. Updating dependencies changes the verification environment.

## Mathlib cache

The Linux verification job uses the following command. It asks for the transitive dependencies of the specific Mathlib modules imported by this project. Run it as one line in either Bash or PowerShell.

~~~sh
lake exe cache get --cache-from=forks --scope=1d458375e60665ed99ef7c4e58146dd6ee3597f4 Mathlib.MeasureTheory.Integral.Bochner.Basic Mathlib.Analysis.SpecialFunctions.Log.Base Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics Mathlib.Data.Nat.Choose.Bounds Mathlib.MeasureTheory.Constructions.Pi Mathlib.MeasureTheory.Measure.Stieltjes Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.FieldSimp Mathlib.Tactic.Ring Mathlib.Topology.Instances.EReal.Lemmas
~~~

This command explicitly trusts binaries from the Mathlib forks cache at the specified commit. The cache client may print a security notice for this selection. Use only a source you trust. Download availability can change. To compile dependencies locally instead, skip the cache command and run `lake --no-cache build` in a fresh checkout. This can take substantially longer. A build with cached Mathlib still compiles this project's proofs from source.

## Build and inspect

~~~sh
lake build
lake env lean Audit/Main.lean
python3 scripts/verify.py
~~~

On Windows use `python` if that is the name of your Python 3 executable. The last command runs the build itself and then checks the public interface, library inventory, axioms and selected dependency paths. It uses only the Python standard library. Expect the final line

~~~text
Verified 347 modules and 13 public theorems.
~~~

To inspect just one proof, save the following as a Lean file and run it using `lake env lean` followed by its path.

~~~lean
import LeafTesting.Probing.Main
#check LeafTesting.leaf_testing
#print axioms LeafTesting.leaf_testing_via_fano
~~~

## What the checks cover

* `Audit/Main.lean` prints statement types and transitive axioms for all 13 public theorems.
* `Audit/Axioms.lean` checks safe declarations in every imported project module. It rejects project postulates and axiom dependencies outside the standard list. Generated partial and unsafe compiler helpers are excluded from this inventory.
* `Audit/Replay.lean` reads the compiled library modules and replays project declarations in the Lean kernel with external imports trusted. The environment audit sees one declaration per name. Replay also checks alternate bodies with the same name and type, including `C12.Original.fixed_mean`. Each `ALT` line counts variants in a replay round. The `REPLAY` line counts project modules, unique declarations, safe declarations checked and external modules, in that order.
* `Audit/Dependencies.lean` walks both types and proof terms, rejects reachable non-safe project declarations, checks the intended proof routes, and tests the identity of the common construction.
* `scripts/verify.py` checks the source inventory, disallows proof placeholders and selected trust mechanisms, and fails on missing audit output. The lexical scan is conservative and also matches comments. The library uses classic Lean imports. The Lake option `allowNonModules` permits that import style when consuming Mathlib.

The public theorem interfaces and original proof paths are indexed in [theorem-index.md](theorem-index.md). See [verification-scope.md](verification-scope.md) for mathematical assumptions. The expected result is agreement of theorem statements and successful checks. Serialized Lean artifacts may vary across platforms.

## Troubleshooting

If memory is limited, set `LEAN_NUM_THREADS=2` in your shell environment. Start from a fresh checkout when diagnosing stale local outputs. Check the toolchain and the first failing import before investigating later errors. For a failed dependency fetch, record the exact commit, the failing package and whether you used the optional cache. Do not include credentials in a report.
