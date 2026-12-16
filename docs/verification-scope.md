# What the formalization establishes

The [public statements](../LeafTesting/Statements.lean) and [probing interface](../LeafTesting/Probing/Main.lean) give the precise claims checked by Lean. The [joint result](../LeafTesting/Main.lean) groups results about a common construction with the strengthened probing lemma. See the [theorem index](theorem-index.md) for supporting declarations.

## Mathematical scope

* The main construction fixes one countable class over a countable domain across all sufficiently large horizons. Its hard input law may depend on the horizon. A target may depend on the learner and the horizon, and must be fixed before drawing the sample.
* A policy selects a remaining position and an action using the allowed information. Skipping reveals no label. The private seed lives in a probability space in Lean's `Type` universe. For a fixed public list and decision state, the sets of seeds leading to each decision must be measurable. The proof accommodates nondiscrete seeds.
* The concrete class uses a countable discrete domain. The general integrated upper bound in Proposition 7 assumes a nonempty measurable input space and measurable predictors. The deterministic fixed-list bound does not require a probability measure on inputs.
* The threshold in a pointwise result may depend on the target. The example showing a lack of uniformity concerns a particular strategy family. It does not rule out the uniform strategy of Proposition 6.
* The ordinary online upper bound uses sequences fixed before private coins are drawn. The result for preassigned labels gives no upper bound against an adversary that changes labels in response to the learner.

## Proof choices

The formalization uses exact finite sums for independent label noise before integrating over private coins. It proves counting identities in places where the paper uses conditional expectation or waiting times. Specialized exponential-moment estimates suffice for the random table. A repeated enumeration with a cardinality bound suffices for the growing finite set in the fixed-law argument.

The original lower bound can use a weaker probe estimate than the sharp one. Inspect `LeafTesting.leaf_testing` and `LeafTesting.block_tail_bound` for the sharp estimates. The four proofs share model definitions and intermediate lemmas. The information-theoretic routes establish the finite-channel inequalities needed here. General theorems for arbitrary measurable output spaces and arbitrary convex divergences lie outside this scope.

## Trust and interpretation

A successful Lean build checks proof terms against the formal statements in the specified dependency environment. To inspect a particular theorem, run a file containing, for example,

```lean
import LeafTesting

#print LeafTesting.leaf_testing
#print axioms LeafTesting.leaf_testing
#print axioms LeafTesting.joint_results
```

The intended axiom set is contained in `propext`, `Classical.choice` and `Quot.sound`. A theorem can use fewer. The axiom report concerns the named declaration and its transitive dependencies. It cannot establish that a formal statement faithfully captures the intended mathematical claim. For that question, compare its full type, the definitions it uses and the cited paper.

Reproduction assumes a trusted Lean toolchain and its dependencies, including any downloaded build cache. The project does not independently verify the compiler, the Lean kernel or the entire Mathlib development. The paper's empirical motivation, attribution, priority and background citations are outside the formal proof.

## AI assistance

Zhaoqing Wang (Rueco) is the author of the [paper](https://zenodo.org/records/25238900). Generative AI tools, including OpenAI Codex, assisted with mathematical development, formalization, drafting and internal review. See the paper for the author's account. Machine checking and independent peer review answer different questions.
