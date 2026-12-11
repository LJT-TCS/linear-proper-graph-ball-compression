# Companion manuscript

**Linear Proper Sample Compression for Balls in Graphs of Bounded Treewidth**

Lee-Juntong · NUS · itachi12138@gmail.com

[Read the 17-page manuscript](main.pdf) · [LaTeX source](main.tex) · [Bibliography](references.bib)

The paper proves ordinary proper labeled sample compression of total size at most 15(t+1) for balls in finite nonempty unweighted simple graphs of treewidth at most t. It includes complete mathematical proofs, the message and decoder definitions, all point and bit costs, and links to the pinned Lean proof snapshot. The default repository build checks the complete formal proof.

## Build the paper

With Tectonic installed, run from this directory:

```sh
tectonic --untrusted main.tex
```

The supplied PDF was compiled successfully and every page was visually inspected. The bibliography has six cited references and no unresolved citations or cross-references. Generated `main.bbl` is included for archival convenience.

## Proposed venue and format

The proposed venue is **TheoretiCS**, an original-research journal covering theoretical computer science. The graph-theoretic compression theorem fits its scope. The journal uses **single-blind review**, so the author information is retained. It has no page limit or publication charges. Its initial-submission guidance recommends the standard LaTeX `article` class and requires full proofs; this manuscript follows that format. The journal-specific style is reserved for accepted articles.

Official guidance: [submission information](https://theoretics.episciences.org/page/submission-information), [policies and review model](https://theoretics.episciences.org/page/policies).

**Status:** public manuscript prepared for author review; not submitted to a journal or arXiv. Before an actual journal submission, the author should review and take responsibility for the full manuscript, supply any funding declaration, check conflicts and concurrent-submission status, and first post the LaTeX preprint to CoRR/arXiv as the journal requires. Journal acceptance and independent referee review are not claimed.
