# Leaf Testing

Lean 4 formalization of [*Leaf Testing: A Logarithmic Gap in Apple Tasting at Fixed Littlestone Dimension*](https://zenodo.org/records/25238900) by Zhaoqing Wang (Rueco).

In apple tasting, predicting **one** reveals the label. Predicting **zero** hides both the label and the loss. How much can this cost a learner who already knows the input distribution and can inspect and reorder the entire unlabeled sample?

For a **single countable class** of Littlestone dimension between 1 and 20, even this learner incurs expected excess loss of order at least $\sqrt{T\ln T}$ under a suitable i.i.d. law at each sufficiently large horizon. For fixed labeled sequences, the minimax regret has order $\sqrt{T\ln T}$ in all three protocols considered in the paper.

## Build and check

Follow [Reproducibility](docs/reproducibility.md) to prepare the pinned dependencies and Mathlib cache. With Git, Lean's toolchain manager (`elan`), and Python 3 available, run these commands from the repository root.

```sh
lake build
lake env lean Audit/Main.lean
python3 scripts/verify.py
```

The verification script also runs a build. The first two commands let you inspect the project and the audit separately.

## Find a theorem

Import `LeafTesting` for the public interface. The names below are relative to the `LeafTesting` namespace.

| Paper | Lean declaration | What to inspect |
|---|---|---|
| Theorem 1 | `pool_lower_bound` | The hard input law precedes the choice of learner |
| Corollary 2 | `main_corollary` | Fixed sequences, three protocols, matching rates |
| Proposition 3 | `few_marked_inputs` | A bound in terms of distinct marked inputs |
| Lemma 4 | `leaf_testing` | Adaptive probes compared with a fixed set |
| Lemma 5 | `table_exists` | A single table satisfying three constraints |
| Proposition 6 | `fixed_marginal` | What changes when the input law stays fixed |
| Proposition 7 | `pointwise_bound` | A fixed target and the limitation of pointwise guarantees |

To inspect the types and assumptions in your editor, try

```lean
import LeafTesting

#check LeafTesting.pool_lower_bound
#check LeafTesting.main_corollary
#print axioms LeafTesting.leaf_testing
```

Use `LeafTesting.joint_results` to inspect the shared construction and `LeafTesting.block_tail_bound` for the projected probe bound. See the [theorem index](docs/theorem-index.md) for source locations and the [notation guide](docs/notation.md) for definitions.

## Why the last hit is free

A hit is a probe at a marked position. The learner sees a label, never a hit indicator. At the instant it selects its $k$th hit, success is already decided. The proof can stop before reading that label. Only $k-1$ marked labels can affect the probability of reaching this leaf.

Writing $\eta_{n,k}$ for the best success probability of a single fixed set of at most $n$ positions under the row prior, Lemma 4 gives

$$
\Pr(\text{at least }k\text{ hits among the first }n\text{ probes})
\le 4^{k-1}\eta_{n,k}.
$$

The [proof guide](docs/proof-guide.md) follows four routes to this bound and explains how it feeds into Theorem 1. The [overview](docs/overview.md) explains which quantities may vary with the horizon.

## Verification and attribution

The [verification scope](docs/verification-scope.md) describes the probability model, proof choices and trust assumptions. The paper and formalization were developed with substantial assistance from generative AI tools, including OpenAI Codex. The paper contains the author's contribution statement.

Please cite [Zhaoqing Wang, *Leaf Testing: A Logarithmic Gap in Apple Tasting at Fixed Littlestone Dimension*](https://zenodo.org/records/25238900). When reporting a build or using the Lean proofs, identify the exact source revision as well.

[Contributing](CONTRIBUTING.md) · [Changelog](CHANGELOG.md)

## Licensing

Zhaoqing Wang ([@ruecogu](https://github.com/ruecogu)) licenses the Lean sources, scripts and build configuration under [Apache-2.0](LICENSES/Apache-2.0.txt). Repository documentation, including the README, contribution guide, changelog and guides in `docs/`, is licensed under [CC BY 4.0](LICENSES/CC-BY-4.0.txt). The paper is distributed separately under CC BY 4.0. Third-party dependencies retain their own licenses.
