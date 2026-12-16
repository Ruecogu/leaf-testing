# Reading the results

Consider a binary predictor facing $T$ examples. A prediction of one reveals the label. A prediction of zero costs a mistake if the label is one, yet the learner receives no feedback. The three games differ in the learner's access to the **inputs**.

| Protocol | Inputs visible before a decision | Choice of next position |
|---|---|---|
| Pool | Entire list | Any unused position |
| List | Entire list | Next in the given order |
| Online | Prefix through the current input | Next in the given order |

Each position is processed once. Two positions with the same input may have different labels.

## One class, two benchmarks

The construction fixes a countable domain and one countable class $\mathcal H$ of Littlestone dimension $1\le d\le20$. Write $k=\lceil\log_4 T\rceil$. The next two bounds hold for all sufficiently large $T$.

**Theorem 1** compares the learner with a target $h$ chosen before sampling. First choose a law $\mu_T$. For every randomized pool learner that knows this law, there exists a target in the class such that

$$
\mathbb E[L-L_h]\ge\frac{127}{16384}\sqrt{Tk}.
$$

The initial input-label pairs are i.i.d. Given input $x$, the probability of label one is $1/4+3h(x)/4$. Thus $h$ is a Bayes rule. The expectation includes the sample and the learner's independent private randomness. Allowing $h$ to depend on the sample would change the statement.

**Corollary 2** compares the learner with $Q=\min_{h\in\mathcal H}L_h$ on a fixed labeled sequence. Take the expectation over private randomness, then the supremum over sequences, then the infimum over learners. This gives

$$
\frac{127}{8192}\sqrt{Tk}
\le \mathcal R_T^{\rm pool}
\le \mathcal R_T^{\rm list}
\le \mathcal R_T^{\rm online}
\le 3\sqrt{dT\ln T}.
$$

The factor of two comes from fixing a good input list directly. In Theorem 1 the proof averages over lists and uses a lower bound of one half on the probability of a good list. The middle inequalities follow by restricting the learner's choices.

## Which quantities can stay fixed?

Keep the label law from Theorem 1. Let $D_T(A,\mu,h)$ be the expected excess over $h$, let $V_T(\mu)=\inf_A\sup_h D_T(A,\mu,h)$ and set $s(T)=\sqrt{T\ln T}$.

**Proposition 6.** Every fixed input law satisfies $V_T(\mu)/s(T)\to0$. Yet for any positive $r=o(s)$, there exists one fixed law, possibly depending on $r$, such that $\limsup_T V_T(\mu)/r(T)=+\infty$. In particular, choosing $r(T)=\sqrt T$ rules out a square-root bound for some fixed law even with a law-dependent constant.

**Proposition 7.** For a countable class, choose any positive integer sequence $m_T\to\infty$. One learner family achieves $\sup_\mu D_T(A_T,\mu,h)\le 2(m_T-1)/3$ eventually for each fixed $h$. The starting horizon may depend on $h$. For the constructed class there is a single law under which sublinear excess for every fixed target forces excess on the zero target to tend to infinity. Arbitrarily slow divergence is compatible with this requirement.

The [proof guide](proof-guide.md) covers Propositions 3 and 7, Lemmas 4 and 5, and their roles in the construction. See [verification scope](verification-scope.md) for the measurability assumptions.
