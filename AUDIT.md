# Proof audit

The [original question](https://arxiv.org/pdf/2604.02949v1#page=25) asks about treewidth and clique-width. The [formal statement](Research/Question.lean) covers treewidth for finite nonempty unweighted simple graphs. The definition of a ball allows a negative radius, and no finite radius reaches another connected component. See [the definitions](Research/Definitions.lean).

## What the checker establishes

The full build and fresh kernel replay passed with the pinned Lean toolchain. The verifier checks the exact closed target, the explicit integer constant 6, and the axiom dependencies of 14 additional declarations. The reported axioms are `propext`, `Classical.choice` and `Quot.sound`. A source scan found no proof admissions, custom axioms, native decision procedures or unsafe declarations in the proof tree.

[Result and source hashes](verification/result.json) · [Build](verification/build.log) · [Statements and axioms](verification/exact-target.log) · [Replay](verification/kernel-replay.log)

Run `python scripts/verify.py` from the project root. The replay uses the same Lean kernel implementation. It checks the formal development. It cannot check the accuracy of prose, the historical priority of a result, or computational efficiency.

## Reading the claims

- **Fixed caps.** Both caps are chosen before seeing the sample. [Uniform](Research/Proofs/Lead/Uniform.lean) gives a sum at most ⌊16(t+1)/3⌋. It combines the width-at-most-nine theorem, finite state checks for widths 10 through 16, and a three-step recurrence from width 17. The recurrence increases the total by at most 16 every three widths.
- **Combined budget.** [Sharp6](Research/Proofs/Lead/Sharp6.lean) also proves a bound of 5(t+1) on the sum actually sent per sample. The largest retained sample and longest bit string can occur separately. This estimate alone does not give fixed caps of that sum.
- **Worst case.** For each fixed width and bit cap the point lower bound constructs a graph depending on both. The total lower bound is t+1 in the worst case. The maximum VC dimension is separately t+1. The split lower bound 2t−6 applies to the sum of separate positive and negative caps.
- **Exact cases.** The worst totals at widths zero and one are one and two. [Multipartite](Research/Proofs/Lead/Multipartite.lean) proves that two points and zero bits suffice for complete multipartite graphs with at least two nonempty parts. If two parts are nonsingletons, a shattered triple rules out fixed caps summing to less than two. A combined budget of one is possible on the four-cycle $K_{2,2}$. The optimal general constant remains open.

## Paper checks

For Theorem 1.1, [Sharp6.scheme_pos](Research/Proofs/Lead/Sharp6.lean#L1430) gives a single encoder and decoder, the point cap, and the word index bound. The fixed and combined estimates follow from that same bound in `proper_compression_asymptotic` and `combined_proper_compression_asymptotic_4t_sharp`. The public fixed-total statement quantifies over the two caps.

The Lean proof of the VC upper bound uses separator descent. Section 6 gives a direct argument via nearest-site cells and intersecting subtrees. The four-cycle example for combined cost one and the treedepth consequence with fixed total ⌊16d/3⌋ are proved in the article. They are not separate targets of the automated verification.

The [paper](paper/main.pdf) separates the VC example from the trace-counting construction. The former uses one added vertex per proper subset of a clique. In the state count, the values of N at widths 4, 5 and 6 are 3137, 7356 and 17171. The five contributions to the weighted count after normalization are bounded by 1, 3, 2, 4t and 11t+10 for t ≥ 3. The paper gives the linear construction and the exact multipartite argument directly. Corollary 7.1 gives an independent proof for widths 1 through 16. The paper uses a cap of 4t+1 points and minimizes the remaining radius at a chosen wall vertex to save one negative witness. The Lean proof uses a different construction with 4t−1 points at widths 2 through 16. Both establish the same uniform upper bound.

Run `python scripts/check_paper_counts.py` to reproduce the numerical checks in Sections 5 and 7. The [arithmetic checker](scripts/check_paper_counts.py) uses exact integer arithmetic. It checks the table and base cases, while the arguments for completeness of the lists and the recurrence are in the paper.
