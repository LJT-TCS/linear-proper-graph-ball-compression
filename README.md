# Linear proper sample compression for graph balls

**Zhuang Mengjin**, National University of Singapore · zhuang_mengjin@u.nus.edu

For every finite nonempty unweighted simple graph of treewidth at most **t**, the balls admit a proper labeled compression scheme with fixed point and bit caps summing to **at most ⌊16(t + 1)/3⌋**. This gives **K = 6** in the [Lean statement](Research/Question.lean).

[Paper](paper/main.pdf) · [LaTeX and build instructions](paper/README.md) · [BibTeX](paper/references.bib) · [Interactive explanation](explainer.html) · [Uniform bound](Research/Proofs/Lead/Uniform.lean) · [Proof audit](AUDIT.md)

## Original question

Romain Bourneuf, Jędrzej Hodor, Piotr Micek and Clément Rambaud, [*Sample compression schemes for balls in structurally sparse graphs*](https://arxiv.org/abs/2604.02949v1), arXiv:2604.02949v1 (2026), [Section 9, Question 2, p. 25](https://arxiv.org/pdf/2604.02949v1#page=25).

The authors proved an O(t log t) bound and asked whether O(t) suffices for proper compression of balls in graphs of treewidth or clique-width at most t. This result answers the **treewidth** part affirmatively. The clique-width part is outside the scope of this proof.

## What is counted

The [explicit K = 6 theorem](Research/Proofs/Lead/Sharp6.lean) and the [stronger uniform bound](Research/Proofs/Lead/Uniform.lean) use separate caps. The paper also gives a direct treedepth corollary. The weighted extension discussed on pp. 4–5 of the original paper is outside the scope of this result.

The compressor keeps an unordered labeled subsample and a bit string. The decoder is fixed for the graph and always returns a ball. For every realizable sample the returned ball must agree with all original labels. The problem asks for separate point and bit caps fixed in advance for the graph. The graph may be disconnected. Negative integer radii give the empty ball.

| Guarantee | Bound | Lean source |
| --- | --- | --- |
| Fixed caps, all t | Total at most ⌊16(t + 1)/3⌋ | [Uniform](Research/Proofs/Lead/Uniform.lean) |
| Explicit caps, t ≥ 1 | 4t + 2 points and 2t + 3 bits | [Sharp6](Research/Proofs/Lead/Sharp6.lean) |
| Fixed caps, t ≤ 9 | Total at most 5(t + 1) | [Improved5UpTo9](Research/Proofs/Lead/Improved5UpTo9.lean) |
| Combined cost per sample | At most 5(t + 1), also 4t + 2 + ⌊log₂(15t + 16)⌋ for t ≥ 1 | [Sharp6](Research/Proofs/Lead/Sharp6.lean) |
| Treedepth at most d ≥ 1 | Fixed total at most 6d − 1, combined at most 5d | [Sharp6](Research/Proofs/Lead/Sharp6.lean) |
| Worst case at width at most t | At least t + 1 total, exact for t = 0, 1 | [Lower bound](Research/Proofs/Lead/LowerBound.lean), [forests](Research/Proofs/Lead/ForestExact2.lean) |
| Complete multipartite graphs with at least two parts of size ≥ 2 | Minimum sum of fixed caps exactly 2, achieved with 2 points and 0 bits | [Multipartite](Research/Proofs/Lead/Multipartite.lean) |

Combined cost allows the space used by points and bits to trade off within a single message. The two fixed caps can attain their maxima on different samples. The lower bound concerns the worst graph in the class for each width. The construction uses classical choice.

## Reproduce

Install elan and Python 3. The pinned Lean 4.29.1 project uses bundled Init and Std.

~~~sh
lake build
python scripts/verify.py
python scripts/check_paper_counts.py
~~~

The default build includes `Research.Compact.Sharp6`, which applies the shared [nested cover lemma](Research/Proofs/Lead/NestedCover.lean) to graph distance levels. The verifier checks the source manifest, the exact target and explicit constant, axiom dependencies, and a fresh replay of the import closure in the same Lean kernel. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

Download [the HTML explainer](explainer.html) to try the graph example offline.
