# Research log

## Edition under study

[Zenodo 22880994](https://doi.org/10.5281/zenodo.22880994). The [statement index](concordance.md) fixes the source locations. The program in `scripts/check_sources.py` verified the SHA-256 digest of every file in the release and the 3 indexed TeX spans.

## Scope checks

* Result from the corpus, PDF page 8. The source attributes this result to another paper. Check the citation and separate it from the proof specific to this article.
* Result from the corpus, PDF page 9. The source attributes this result to another paper. Check the citation and separate it from the proof specific to this article.

No mathematical correction is inferred from this source check.

## The cut on the circle

The sufficient condition preceding Proposition 2.1 is $k > 2(a+|c|)$. Move the cut so that the centres are symmetric about zero. The extreme endpoint distance is now $(a+|c|)/(2k)$. The open arcs exclude their endpoints. Equality at $1/2$ is admissible. See [midpoint_overlap and source_table](../RareEventsOverview/Table.lean).

## One active category per source site

For $q=(2a-b)/k$, the exact single-site distance between the categorical triple and the three independent Poisson arrivals is $L=q(1-e^{-q})$. The event of exactly one arrival witnesses the lower bound. Keeping the lesser mass on the four source atoms yields a submeasure of mass $1-L$. Taking its product gives

$$
d_{\rm TV} \le 1-(1-L)^k \le k L \le (2a-b)^2/k.
$$

[Cells.lean](../RareEventsOverview/Cells.lean) gives the one-site proof. [Grid.lean](../RareEventsOverview/Grid.lean) proves independence of the whole category array from the common shift and transports the estimate to every measurable readout of the shift and array. The particular output is a counting measure on the real line with multiplicities.

## Distinct occupied sites and arrivals

Section 2.3 uses the expression “active target germs”. The quantity $2a-b$ counts expected arrivals. An occupied site can have several arrivals. Its occupancy probability is $1-e^{-q}$, so the expected number of occupied sites is $k(1-e^{-q})$. The distinction also matters for the word “simple” on a fixed grid. Independent Poisson counts on atomic support can have multiplicities. Use “independent Poisson counts” when describing that comparison.
