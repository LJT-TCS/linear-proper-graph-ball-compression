# Linear proper sample compression for graph balls

**Lee-Juntong**, National University of Singapore · itachi12138@gmail.com

For every finite nonempty unweighted simple graph of treewidth at most **t**, the balls admit a proper labeled compression scheme of total size **at most 6t + 5**. This gives **K = 6** in [the fixed problem](Research/Question.lean). The graph may be disconnected. Negative integer radii give the empty ball.

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Interactive explanation](explainer.html) · [Main Lean proof](Research/Proofs/Lead/Sharp6.lean)

## What is counted

The compressor keeps an unordered labeled subsample and a bit string. The decoder is fixed for the graph and always returns a ball. For every realizable sample the returned ball must agree with all original labels. The problem asks for separate point and bit caps fixed in advance for the graph.

| Guarantee | Bound | Lean source |
| --- | --- | --- |
| Fixed caps, t ≥ 1 | 4t + 2 points and 2t + 3 bits | [Sharp6](Research/Proofs/Lead/Sharp6.lean) |
| Fixed caps, t ≤ 9 | Total at most 5(t + 1) | [Improved5UpTo9](Research/Proofs/Lead/Improved5UpTo9.lean) |
| Combined cost per sample | At most 5(t + 1), also 4t + 2 + ⌊log₂(15t + 16)⌋ for t ≥ 1 | [Sharp6](Research/Proofs/Lead/Sharp6.lean) |
| Treedepth at most d ≥ 1 | Fixed total at most 6d − 1, combined at most 5d | [Sharp6](Research/Proofs/Lead/Sharp6.lean) |
| Worst case at width at most t | At least t + 1 total, exact for t = 0, 1 | [Lower bound](Research/Proofs/Lead/LowerBound.lean), [forests](Research/Proofs/Lead/ForestExact2.lean) |

Combined cost allows the space used by points and bits to trade off within a single message. The two fixed caps can attain their maxima on different samples. The lower bound concerns the worst graph in the class for each width. The construction uses classical choice.

## Reproduce

Install elan and Python 3. The pinned Lean 4.29.1 project uses bundled Init and Std.

~~~sh
lake build
python scripts/verify.py
~~~

The default build includes the modular development and the standalone proof, namespaced as `Research.Compact.Sharp6` to allow both to coexist. The verifier checks the source manifest, the exact target and explicit constant, axiom dependencies, and a fresh replay of the import closure in the same Lean kernel. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

The treewidth question comes from Section 9 of [Bourneuf, Hodor, Micek and Rambaud](https://arxiv.org/html/2604.02949v1). Download [the HTML explainer](explainer.html) to try the graph example offline.
