# Critical review of the revised exposition

**Recommendation.** The revised article and one project covering sixteen compared Lean statements are ready for the author's submission decision. The project proves the survey's own numbered proposition and the calculations identified in [the coverage map](coverage.md). Four research papers are sources of further results. A submission should keep this distinction in its description.

This is an AI-assisted adversarial reading of [the revised article](../paper/rare_events_en.pdf) and [proof revision 519a84f](https://github.com/Vulkin-prog/rare-events-overview-lean/tree/519a84fca45a938f962e379f92ce39888092dec9). It is separate from specialist peer review and registry evaluation. No submission was made.

## Attempts to falsify the statements

**Does the shared shift conceal a mixture?** Conditioning only one category would leave a potential dependence across sites. The proof transports the entire Haar product by a translation vector, retains the shift, and computes the joint law. A discrete or constant shift changes none of the argument. An input array chosen dependently on the shift would violate the specified product source.

**Is the new endpoint valid?** The seam can meet an outer endpoint at equality in $k\ge a+|c|$. The arcs are open. At $c=0$ and $a=k$, the entire circle except one point is in both arcs and $q=1$. At $|c|=a$ there is zero overlap. The original, narrower range did not test these possibilities. The [exact partition check](../scripts/check_endpoints.py) cuts the unrotated circle at both sets of genuine endpoints. It matched 8,192 rational tables, including 248 parameter triples at equality and 136 with saturated activation. Outside the range, $k=1$ and $a=c=3/5$ give overlap $1/5$ by wrapping, against a prediction of zero from the unadjusted formula. The revision now displays this example. The example uses an equivalent shift and the table at equality.

**Can a mass difference increase when observed?** The common measure is obtained at the triple level. The event of exactly one arrival witnesses equality there. After projection an inequality is all that is needed. The product estimate is an upper bound and carries no optimality claim. The displaced-band equality has its own witness, since every nonempty second family hits the middle band in exactly one construction. An empty second family leaves all other positions common.

**Do the moments follow from variation?** They require integrability. The proof computes the single-site moments, sums the independent variances, and checks the Poisson sums separately. An early revision described the disjoint-case covariance with the wrong level of aggregation. The final text gives $-a^2/k^2$ for the indicators at one site and $-a^2/k$ for the two totals. The void test uses a bounded event. The limit in (2.9) exists by convergence of the distance to a fixed reference measure.

**Does a Poisson arrival mean an occupied site?** At $q=1$ the expected number of arrivals is $k$ and the expected number of occupied sites is $k(1-e^{-1})$. This separates the two meanings even though both are asymptotic to the same constant in the fixed-parameter regime. The article distinguishes them and allows multiplicities throughout. The independent comparison is a count law on atomic support.

**Can the finite rank test accidentally count an irrelevant prime?** At 100 the exponent of 5 is even. The Lean test uses seven relevant bits and counts 16, 16 and 4 successes among 128 assignments. The archived Python test includes the eighth bit and gives exactly the same probabilities and ranks 3, 3 and 5. The general affine result includes incompatible right-hand sides. The displayed square is a dependency and does not by itself establish compatibility.

**Can sparse primes be discarded?** The density is unbounded at zero. Its logarithmic singularity is integrable even after squaring. With arc mass τ/N, multiplying the exact probability by the true dyadic prime count gives a second contribution τ. The constant 2τ is obtained after a comparison at the moving mean, then continuity in the mean. The cited uniform comparison, with its precise mask and conditioning assumptions, is indispensable.

**Can the growing collection of channels hide mass?** For a fixed finite set of exceptional primes the reciprocal-height majorant is summable. Passing from individual displacements to the series uses this majorant. A varying exceptional set would need another estimate. The spatial window test uses strict inequalities. Tangency leaves no overlap of positive length.

**Can a record be announced before recognition?** The visible-length formula tests the previous maximum and preserves ties. The counter resets at the initial prefix, the historical maximum persists, and the terminal queried prefix is $n+1$. The hard-scale asymptotic is supplied by Long runs. The deterministic proof checks the floors, two intensity estimates and shell conditions. The statement of the Brownian projection and the distinction between the two occupation intervals were checked against Records and scale flows. No path convergence is claimed as a theorem of this Lean library.

## Evidence and limits

The [six local kernel reports](comparator-report.json), [declaration audit](axioms.json), [rendering check](rendering.json), [two source diagnostics](check_elementary_calculations.json), [binary test](check_binary_and_germs.json), [new endpoint checks](endpoint-checks.json), [literature record](bibliography.md) and [PDF checks](pdf-audit.json) are separate evidence. The two original diagnostics total 4,727 assertions. Finite tests leave the asymptotic arguments to their proofs.

The revised PDF has sixteen pages. All fourteen bibliography keys are cited. Internal page links resolve and all 41 tabulated source headings were found in the cited editions. Access limitations for third-party publications are recorded in the literature log. The texts of the external research papers were checked at the relevant points, without a new proof of all their dependencies. The human author retains the decision to submit.
