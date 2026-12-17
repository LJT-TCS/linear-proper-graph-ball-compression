# Linear Proper Sample Compression for Balls in Graphs of Bounded Treewidth

Lee-Juntong, National University of Singapore

[Manuscript](main.pdf) / [LaTeX source](main.tex) / [Bibliography](references.bib) / [Lean development](../Research.lean)

From this directory run `tectonic --untrusted main.tex` or use the following sequence.

~~~sh
pdflatex -no-shell-escape main.tex
bibtex main
pdflatex -no-shell-escape main.tex
pdflatex -no-shell-escape main.tex
~~~

The arXiv source bundle contains `main.tex`, `references.bib` and the generated `main.bbl`. For the formal build and the numerical checks see the [audit](../AUDIT.md).
