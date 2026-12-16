# Proof guide

For the search argument alone, open `LeafTesting.Probing.Main`. For the application to the fixed class, import `LeafTesting`. The [theorem index](theorem-index.md) connects the paper to the source files.

## 1. From adaptive probes to a fixed set

Fix the input list. Row $i$ marks a set $R_i$ of **positions**. A hidden row has prior weights $\pi_i$. Repeated rows are allowed. The learner may use the visible history, the remaining positions and its own randomness. It never learns the hidden index from the protocol.

Let $S$ be the first $n$ probed positions, or all probed positions if there are fewer. For $1\le k\le n\le T$, success on row $i$ means $|S\cap R_i|\ge k$. A fixed set benchmark is

$$
\eta_{n,k}=\max_{|U|\le n}\sum_i\pi_i\,\mathbf{1}\{|U\cap R_i|\ge k\}.
$$

The maximum is outside the sum. Moving it inside would allow a different probe set for each hidden row.

### Inspect the cut

Fix the private coins. For each row separately, stop at the action selecting the $k$th hit among the first $n$ probes. Record the observations already read and the selected position. The answer to the current probe and every subsequent observation can vary freely. These events partition success. The cut uses the hidden row only in the analysis.

Under the reference law all bits are independent Bernoulli variables with mean $1/4$. Relative to that law, skips and unmarked probes contribute a factor of one. A marked probe already read contributes four for a one and zero for a zero. Exactly $k-1$ marked answers have been read at a success leaf. Summing the leaf inequalities gives

$$
P_i(E_i)\le 4^{k-1}P_0(E_i).
$$

Under $P_0$ the full run produces the same random set for every row. Average over rows, bound the prior score of each realized set by $\eta_{n,k}$, then average over the private coins.

**Check the endpoint.** If $k=n=1$, success depends on the first position probed. No earlier probe could have supplied a label. The comparison factor is one even if later feedback under the two laws differs greatly.

### Four ways to check Lemma 4

```lean
import LeafTesting.Probing.Main

#check LeafTesting.leaf_testing_via_cuts
#check LeafTesting.leaf_testing_via_ratio
#check LeafTesting.leaf_testing_via_leakage
#check LeafTesting.leaf_testing_via_fano
```

| Route | Key verification |
|---|---|
| Cuts | Every successful history reaches exactly one success leaf. Each extension of its prefix belongs to that leaf. |
| Ratio | Switch to reference feedback at the cut, including any unread label there. This preserves success and bounds the density on full auxiliary transcripts. |
| Leakage | Map auxiliary transcripts to probe sets. Sum the largest output probabilities over the positive prior support, one maximum per output. This gives exponential maximal leakage at most $4^{k-1}$. |
| Fano | Use $f(u)=(u-4^{k-1})_+$ and loss $\mathbf{1}_{E_i^c}$. Each auxiliary divergence is zero. The strict binary tests yield the failure bound by a supremum. |

The routes share lemmas. For Fano, write $\rho=\sum_i\pi_i P_0(E_i)$. If $0<4^{k-1}\rho<q\le1$, the binary divergence is $q-4^{k-1}\rho>0$. The endpoint follows by taking a supremum over admissible $1-q$. Zero reference probability and the saturated case $4^{k-1}\rho\ge1$ are handled separately.

**Why switch laws?** Probe two marked positions and take $k=1,n=2$. Success is certain. The probability of two positive answers is one under the true law and $1/16$ under reference noise. A density bound of one on the true full transcript would be false.

## 2. Build a class with hard search and small dimension

At block size $N$ put $k=\lceil\log_4 N\rceil$, $p=\sqrt{k/N}/16$ and $n=\lfloor pN\rfloor$. Lemma 5 supplies a table with $N^5$ rows and $N^3$ columns.

* Each row marks at least a $3p/4$ fraction of the columns.
* For each set of at most $n$ columns, at most a $4^{-2k}$ fraction of rows have at least $k$ hits.
* No 32 distinct rows share 16 distinct marked columns.

Fix one table per sufficiently large block. Include the zero function and each row indicator, extended by zero off its block. A depth-21 shattered tree would admit a path starting with 16 positive labels on distinct inputs in one block. At most 31 rows could remain. The next five levels would require 32 distinct functions.

Proposition 3 explains why a class with few marked inputs would be unsuitable. For a target marking at most $m$ distinct inputs, skip inputs appearing at most $\sqrt{T/m}$ times. On the rest, probe until the first zero at that input. The expected excess is at most $(5/3)\sqrt{mT}$.

## 3. Turn rare success into excess loss

On a good list the sampled columns inside block $N$ are distinct and every row marks at least $pN/2$ positions. Projection to that block drops other positions. Under the uniform row prior the success bound becomes

$$
4^{k-1}4^{-2k}=4^{-(k+1)}\le 1/N.
$$

See `LeafTesting.block_tail_bound`. This works for $N=T$ and for a learner that interleaves probes from other blocks.

Write $B$ for skipped marked positions and $C$ for probed unmarked positions. On a fixed list, expected excess equals the expectation of $B+C/2$. The identity follows by revealing fresh noise only at the selected position. On failure, either there are too few probes to cover the marks or at least $n-k$ of the first $n$ probes are unmarked. Thus $B+C/2\ge pN/4$ for large $N$.

Apply the event estimate to this **nonnegative count**. Conditioning the original label noise on failure could change its mean. Averaging over inputs before selecting a row gives the target for Theorem 1. Fixing one good list and averaging over its labels gives the fixed-sequence lower bound in Corollary 2.

## 4. Upper bounds and limits

For the online upper bound, one expert for each subset of at most $d$ rounds suffices to replicate any comparator on a fixed sequence. A necessary flip lowers the dimension of the surviving class. A signed gain estimate on probes gives the bound $\sqrt{8T\ln N'}$ for $N'$ experts.

For Proposition 6 the upper bound splits a visible pool into a growing finite part of the domain and its complement. The lower bound mixes disjoint hard blocks. At horizon $T$ a block of mass $w$ with $Tw=N$ supplies the obstruction at scale $N$.

For Proposition 7 a zero observation eliminates every surviving hypothesis that marked the probed input. Once the true target is included, it always survives. The lower bound compares a zero target with single-mark alternatives on a fixed countable support. Sublinear excess for each alternative eventually forces a probe at each of finitely many designated points under the zero target. The number of such points can be arbitrarily large.
