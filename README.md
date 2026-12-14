# Rare events in multiplicative sequences: Poisson laws, clusters, and observation

Lean 4 project for Brice Pouly’s [paper on Zenodo](https://doi.org/10.5281/zenodo.22880994). The target is a single Palomar record covering this paper.

**Status — Proposition 2.1 proved.** [Grid.lean](RareEventsOverview/Grid.lean) proves the marginal and joint claims for the actual shifted inputs. The assumptions allow equality in the weaker restriction $k \ge a+|c|$. The [research log](docs/findings.md) describes the sharper bound. Run `lake exe cache get` and `lake build` for Lean. Sections 1 and 2 have supporting proofs, including [exact distances for the moved band](RareEventsOverview/Bands.lean), [occupancy](RareEventsOverview/Arrivals.lean), [the generating function](RareEventsOverview/PoissonMoments.lean) and [the wrong-limit test](RareEventsOverview/Voids.lean). Survey illustrations and the article review are in progress.

The [concordance](docs/concordance.md) locates 3 statement environments by PDF page and TeX file. The edition, archive and PDF digests are fixed in the [source manifest](docs/source.json). Run `python3 scripts/check_sources.py` to verify the release.

The toolchain is [Lean 4.37.0-rc2](lean-toolchain), with Mathlib at the corresponding release candidate. The [research log](docs/findings.md) tracks changes to hypotheses, mathematical improvements, corrections and obstacles as proofs are developed.

Software is licensed under [Apache-2.0](LICENSE). The paper and its headings retain [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). OpenAI Codex (GPT-6) prepared the index and project files at the author’s request.
