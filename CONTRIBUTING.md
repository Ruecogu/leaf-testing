# Contributing

For a possible mathematical discrepancy, identify the paper statement and the Lean declaration. Include the exact assumptions under which you see a difference. A short counterexample or a smaller Lean statement is especially useful.

For a build failure, include the source revision, operating system, output of `lake env lean --version`, command that failed and first relevant error. Remove private paths, credentials and unrelated log entries.

## Proposed changes

1. Follow the [reproduction guide](docs/reproducibility.md) and start from a clean build.
2. Keep the mathematical change separate from toolchain or formatting changes. If the statement changes, explain the old and new quantifiers and any new assumptions.
3. Keep the public interface, [theorem index](docs/theorem-index.md) and documentation in sync. Explain which results use the change.
4. Run the checks below and report any step you could not run.

```sh
lake build
lake env lean Audit/Main.lean
python3 scripts/verify.py
```

Please avoid proof placeholders, new axioms and workarounds that bypass kernel checking. Keep generated build products, caches and machine-specific settings out of the source tree. Describe substantive use of AI tools in your change summary.
