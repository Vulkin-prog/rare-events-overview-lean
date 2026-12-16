# Rare events in multiplicative sequences

[Lean 4.37.0](lean-toolchain) · [Mathlib `b19a33db3379`](lake-manifest.json) · [Local comparison](docs/comparator-report.json) · [Statement rendering](docs/rendering.json)

Brice Pouly’s [exposition on Zenodo](https://doi.org/10.5281/zenodo.22880994) asks how two disjoint windows can each have a Poisson limit of mean one while their joint void probability tends to $e^{-3/2}$. The [circle experiment](RareEventsOverview/Model.lean) tracks the shared input from which the two hits arise.

[Revised article](paper/rare_events_en.pdf) · [LaTeX source](paper/rare_events_en.tex) · [Critical review](docs/counter-review.md) · [Changes](docs/findings.md) · [Literature](docs/bibliography.md)

**One Palomar candidate, sixteen statements.** The [statement file](Challenge.lean) and [proofs](Solution.lean) cover the paper’s own Proposition 2.1, the three category counts, the Poisson marginals, the Hermite total, the void obstruction and the spatial effect of moving one family of points. The [coverage map](docs/coverage.md) separates these results and the supporting calculations from the research theorems cited in the exposition. The record has not been submitted.

For $b=(a-|c|)_+$, $q=(2a-b)/k$ and $D=q(1-e^{-q})$, the same-grid bound, jointly with any common shift, is

$$
d_{\mathrm{TV}}\le 1-(1-D)^k\le kD\le (2a-b)^2/k.
$$

It holds for $k\ge a+|c|$ with $a>0$. Moving the second band preserves the family counts. Its exact TV cost is $1-(1-a/k)^k$ in the source and $1-e^{-a}$ in the target. See the [research log](docs/findings.md).

## Replay

Use [Lean v4.37.0](lean-toolchain), the pinned [Lake manifest](lake-manifest.json) and Python 3.11 or newer. The comparator runs on Linux with its required sandbox and checker binaries.

```sh
lake exe cache get
lake build
python3 scripts/axioms.py --check
lake comparator --paranoid --json
```

The 16 proof placeholders in Challenge are the named tasks. Solution and the research library have none. [The comparator](docs/comparator-report.json) accepted all sixteen locally with six successful kernel reports. The [axiom inventory](docs/axioms.json) checks 288 named declarations including instances against `propext`, `Classical.choice` and `Quot.sound`. See the [local validation](docs/validation.json) and [Verso rendering](docs/rendering.json). Palomar runs its own checks and review.

## Editions and evidence

* The [source manifest](docs/source.json) and [concordance](docs/concordance.md) identify the Zenodo release. Run `python3 scripts/check_sources.py` to verify it.
* [Source locators](docs/source-locators.csv) give 41 page references. Supply the six [pinned PDFs](docs/locator-sources.json) to `python3 scripts/check_locators.py DIRECTORY`. It uses `pdftotext`.
* [Literature review](docs/bibliography.md) records new citations, exact passages and access limits.
* Reproduce the original finite diagnostics with `python3 paper/diagnostics/check_binary_and_germs.py --output /tmp/binary.json` and `python3 paper/diagnostics/check_elementary_calculations.py --output /tmp/elementary.json`. See the [540 checks](docs/check_binary_and_germs.json) and [4,187 checks](docs/check_elementary_calculations.json).

The Lean development and new scripts use [Apache-2.0](LICENSE). The manuscript, its original diagnostics and the quoted headings retain [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [provenance and reuse](docs/reuse.md) and [formalization metadata](formalization.yaml). OpenAI Codex (GPT-6) assisted at the author’s request.

## Rebuild the manuscript

The bibliography and both TikZ figures are included in the LaTeX source. With TeX Live, run the following commands from the repository root.

```sh
python3 scripts/check_endpoints.py
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error rare_events_en.tex
```

The [PDF audit](docs/pdf-audit.json) records the files checked. The proof commit linked by the PDF predates the manuscript commit and fixes the Lean sources without a circular reference. The manuscript describes the release candidate used at that commit. The checks in this repository have been repeated on the stable release.
