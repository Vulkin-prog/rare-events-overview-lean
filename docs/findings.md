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

[Arrivals.lean](../RareEventsOverview/Arrivals.lean) proves both mean formulas and the strict inequality on the full parameter range.

## Changing the second band

The two count vectors agree pointwise after their bands are relabelled. [Bands.lean](../RareEventsOverview/Bands.lean) strengthens the qualitative distinction in Section 2.4 to an equality. For any law of the category array, the spatial distance equals the probability of at least one second-family hit. The middle-band void event attains it, and restricting the array law to that event gives a common submeasure. The distance is $1-(1-a/k)^k$ for the source and $1-e^{-a}$ for the target.

## The wrong distribution of the total

The distance to every fixed reference law on natural counts converges to the corresponding distance from the Hermite law. This follows by the reverse triangle inequality. [Voids.lean](../RareEventsOverview/Voids.lean) gives this stronger conclusion and the original lower bound from the event of no points. No moment convergence is inferred from total variation. [SourceMoments.lean](../RareEventsOverview/SourceMoments.lean) and [PoissonMoments.lean](../RareEventsOverview/PoissonMoments.lean) compute the moments by separate integrability and variance arguments.

## Arithmetic and clock illustrations

The private-coordinate identity works for any law on a countable environment and a finite additive group. The binary calculation is recovered by taking vectors over the two-element field. The unique decomposition into an exceptional and a regular part retains all prime powers. The reciprocal height series converges for any finite list of real bases at least two. In fact the inverse height is bounded by the product of $(3/4)^{|v_i|}$. Summing this product on finite boxes gives summability. The weighted overlap equivalence uses domination by this summable bound multiplied by the interval length.

The example with logarithmic density now has separate calculations of the two intensity limits, a proof of the prime proportion tending to zero, and an explicit TV estimate for changing the mean. The count comparison remains an input from the cited research article.

For the clocks, the full asymptotic for the hard scale is stronger than needed. Writing $H=\log M$ and $w=\sqrt{H\log H}$, it suffices to have $w/2\le V_M\le w$ eventually. The [clock bounds](../RareEventsOverview/Shells.lean) control both floors and the ceiling. For instance $|\log\Lambda-w/4|\le2$ and $|\log(\Lambda 2^{-T})-w/8|\le3$ hold above the explicit threshold in [Clocks](../RareEventsOverview/Clocks.lean). These are deterministic results.

## References and reproduction

All 41 original locators led to the specified pages. Five PDF names in the supplied index had drifted. Both Long runs PDFs include the suffix (1) on Zenodo. The two Records PDFs use version 2.1 and the Arithmetic clusters PDF uses version 1.1. The updated [locator table](source-locators.csv) records the release names. These corrections preserve the four DOIs.

The first independent statement comparison stopped at the grid definition. The source expressions agreed, but numeral and instance proof constants had module-specific names. [Model](../RareEventsOverview/Model.lean) places the 39 auxiliary definitions for the statements in the same order as in [Challenge](../Challenge.lean), so that the generated names agree. The comparison still checks the bodies of the definitions.

## Changes following critical review

The revised text distinguishes disjoint-arc indicator covariance $-a^2/k^2$ at a single site from covariance $-a^2/k$ for the totals. At the endpoint of the enlarged parameter range the true overlap still agrees with the table. Beyond that range a shift of $3/5$ on the unit circle at $a=3/5$, $k=1$ gives overlap $1/5$ through the representative $-2/5$. The [rational endpoint checks](endpoint-checks.json) include this failure of unrestricted extrapolation.

The fixed-reference convergence justifies replacing the lower limit in (2.9) by a limit. The bound in (2.11) also inherits the product refinement. See the [critical review](counter-review.md) and [literature record](bibliography.md).
