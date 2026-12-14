# Source concordance

Brice Pouly, [Rare events in multiplicative sequences: Poisson laws, clusters, and observation](https://doi.org/10.5281/zenodo.22880994). The statement headings and source locations refer to the [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) Zenodo release. This index pairs the printed headings with TeX environments in input order. It includes 3 entries. Labels, when shown, are taken from the statement. A heading may introduce an external input, a conditional statement or a result proved in the paper. The index records their locations without assigning proof status.

Page numbers count PDF pages starting at one. File paths are relative to the root of the source ZIP. [The machine-readable index](statements.json) includes full paths and SHA-256 digests of the inclusive line spans, with LF line endings and no final newline. The `refs` field lists explicit LaTeX cross-references in the statement only. It does not describe the proof dependencies.

## `article_chapeau_v1_2_en.pdf`


### `article_chapeau_v1_2_sources/article_chapeau_v1_2_en.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Proposition 2.1 | 4 | 210–217 | `Same-grid comparison` |
| Result from the corpus | 8 | 354–361 | `\emph{Long runs}, Theorem 1.1` |
| Result from the corpus | 9 | 387–404 | `\emph{Arithmetic clusters}, Theorem 3.1` |

## Reproduce the source check

Run `python3 scripts/check_sources.py` from the project root, or supply a directory containing the original ZIP and PDF files as its argument. It checks every artifact against [the pinned release](source.json), reads the TeX in memory and verifies the span digests. This is a source-integrity check. Correct interpretation of every statement still requires reading the paper.
