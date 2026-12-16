# From paper notation to Lean

The public interface lives in `LeafTesting`. The statements refer to definitions in the implementation namespace `C12`. In the tables below, `Ber` abbreviates `C12.Matrix.Ber`. Follow a name in the editor to see the definition used by a theorem.

## The game

| Paper | Lean | Meaning |
|---|---|---|
| $T$ | `T : ℕ` | Horizon. `List.range T` enumerates positions from zero to $T-1$. |
| $\mathcal X$ | `C12.Matrix.X` | A block index paired with a column in that block |
| $\mathcal H$, $h(x)$ | `Ber.H`, `Ber.predict h x` | Image class and evaluation |
| $d$ | `C12.Dim.HasDim` | Exact Littlestone dimension on a specified set of inputs |
| $A$ | `C12.Matrix.Learner Ω` | Private seed and public list determine a policy |
| $\mu_T$ | `ν : Measure X` in `pool_lower_bound` | Input law |
| Private coins | `μ : Measure Ω` in `pool_lower_bound` | An independent probability law on seeds |
| $L-L_h$ | `Ber.lossDiff` | Realized loss difference on the original labeled sample |
| $Q$ | `C12.Empirical.Q` | Least loss on the realized sequence within the class |
| $\mathcal R_T$ | `Ber.value` | Minimax regret with mode `.pool`, `.list` or `.online` |
| $D_T(A,\mu,h)$ | `Ber.D` | Expected excess over the specified target |
| $V_T(\mu)$ | `Ber.V` | Worst target after fixing the strategy, then infimum over strategies |
| $s(T)$ | `C12.Marginal.scale` | $\sqrt{T\ln T}$ |

The probability measure on inputs and the probability measure on seeds have different roles. In particular, `InitialLaw` constrains the **initial** sample and seed. The observed sequence after adaptive reordering can have a different law.

## The search problem

| Paper | Lean | Meaning |
|---|---|---|
| $\pi$ | `p : C12.Probe.Prior I` | Weights on a finite row index type, summing to one |
| $R_i$ | `r i : ℕ → Bool` | Membership of a position in the marked set of row $i$ |
| $S$ | `C12.Probe.first` | Probe positions truncated to the first $n$, in order |
| $E_i$ | `C12.Probe.event` | At least $k$ marked probes in that prefix |
| $\eta_{n,k}$ | `C12.Probe.score` at the maximizing list | A single maximum for all rows and all strategies |
| Success leaf | `C12.Aux.Tip` | A history and the next probe position, before its label |
| $\rho$ | `C12.Aux.rho` | Reference success probability averaged over rows for the fixed policy |

In `leaf_testing` the variable `π` denotes the **policy as a function of the seed**. The prior in the paper is called `p` in this declaration. The list `xs` contains distinct position identifiers. The input values at those positions can repeat. The event counts a hit even if the label at that probe has yet to be revealed.

## Indexing and limits

* Table rows and columns use one-based indices. In `block_tail_bound`, `i : Fin (N^5)` becomes row `i.val + 1`.
* `Real.log` is the natural logarithm. `⌈Real.logb 4 (T : ℝ)⌉₊` rounds the base-four logarithm up to a natural number.
* `∀ᶠ T in atTop` means “for all sufficiently large horizons”. If it follows `∀ h`, the threshold may depend on the target.
* The infinite upper limit in `fixed_marginal` uses `EReal`, where `⊤` represents positive infinity.
