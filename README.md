# Linear proper sample compression for graph balls

Every finite nonempty unweighted simple graph of treewidth at most t admits an ordinary proper labeled sample compression scheme of total size at most **15(t+1)**. Retained vertices form an unordered labeled subsample; every auxiliary bit is charged. The decoder always returns a graph ball.

Author: **Lee-Juntong**, NUS · itachi12138@gmail.com.

## Build and verify

Install Lean using elan. The toolchain is pinned by `lean-toolchain`; the proof uses bundled Init/Std and no external Lean dependencies.

```sh
lake build
python scripts/verify.py
python scripts/measure.py
```

The default build includes the entire proof. The verifier checks the closed theorem `Research.Compact.Nested.graph_ball_compression_15 : Research.Question`, its theorem-declaration status and standard axiom dependencies, then runs `leanchecker --fresh` over the whole import closure. Allowed axioms are `propext`, `Classical.choice`, `Quot.sound`. The exact source hashes and verification logs are recorded in `proof-manifest.json` and `verification/`.

## Result and scope

The target is the proper treewidth branch of the question in Bourneuf, Hodor, Micek and Rambaud, [*Sample compression schemes for balls in structurally sparse graphs*](https://arxiv.org/html/2604.02949v1). The theorem concerns ordinary messages, including all point and bit costs. The construction is classical and noncomputable; no running-time or optimal-constant claim is made. Integer radii allow an empty ball; the graph may be disconnected.

The fixed formal statement and definitions are in [Question.lean](Research/Question.lean) and [Definitions.lean](Research/Definitions.lean). The proof starts at [Research.Proofs.Lead.Nested15](Research/Proofs/Lead/Nested15.lean).

## Source size

The baseline proof had 1757 nonblank code lines and 82736 code characters across its transitive local proof dependencies. This version has 570 lines and 30288 characters: **32.44%** and **36.61%** of the baseline, respectively. All imported local helper proofs count. Full accounting is in [proof-metrics.json](proof-metrics.json).

[baseline-k20.zip](baseline-k20.zip) preserves the complete older K20 source closure as a separate optional build. It is not imported by the current proof. `scripts/measure.py` checks both source closures and all recorded counts and hashes. The same measurement rules exclude fixed problem definitions, bundled Init/Std, comments, string contents and indentation on both sides.

## Paper

[Read the companion manuscript](paper/main.pdf) · [LaTeX and bibliography](paper/) · [Venue and build guidance](paper/README.md)

The 17-page article includes complete mathematical proofs and is prepared in the initial-submission format recommended by TheoretiCS, a single-blind journal. Author: Lee-Juntong, NUS. It is a public manuscript for author review and has not been submitted. Theorem verification establishes the formal proposition; mathematical exposition, source correspondence and bibliographic comparisons are reviewed separately.
