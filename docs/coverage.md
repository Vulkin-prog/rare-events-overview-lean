# From the exposition to the proof

The source is the [versioned Zenodo record](https://doi.org/10.5281/zenodo.22880994). See [source digests](source.json) and the [three printed statement panels](concordance.md). The exposition contains one numbered result of its own. The remaining two panels explicitly quote *Long runs*, Theorem 1.1 and *Arithmetic clusters*, Theorem 3.1. The revision keeps that distinction.

## Sixteen statements compared as one project

[Challenge](../Challenge.lean) imports Mathlib and defines the experiment independently. Each statement is in `RareEventsOverview.Results`. The [solution](../Solution.lean) points into the library namespace `RareEventsOverview`. Dropping `Results.` gives the corresponding proved name. [The comparator configuration](../comparator.json) has no definition holes.

| Published location | Lean names | Exact interpretation |
|---|---|---|
| §2.1, table after (2.2) | `source_table`, `observed_joint_law` | Haar probability on the additive circle. The shift has arbitrary law. Categories encode first only, second only and both as three natural counts. No hit gives the zero vector. |
| §2.2, (2.5) and extension | `one_distance` | Exact TV between the category vector and the vector of independent Poisson arrivals. Equality holds even at activation probability one. |
| Proposition 2.1 | `joint_readout`, `grid_comparison` | An arbitrary measurable observation of the shift and array, then both spatial laws in the paper. TV is half Mathlib's `tvDist`. The bound includes the original quadratic term and the product refinement. |
| §2.3, (2.6)–(2.7) | `counts_comparison`, `count_convergence`, `marginal_laws`, `hermite_law` | Both laws are constructed from their actual inputs. The limiting triple has independent rates a−b, a−b and b. Its two projections are Poisson and its total has jumps of sizes one and two. |
| §2.3, (2.11) | `independent_bound` | Independent arrivals at each grid point, keeping the original point intensity. This includes the filling cost. |
| §2.3, interpretation before (2.8) | `target_occupancy` | Two expectations on the target product measure and their strict order. |
| §2.3, (2.8)–(2.10) | `source_void`, `reference_convergence`, `wrong_reference` | The finite void, convergence of distances to a fixed reference and the original lower bound against the proposed Poisson alternative. |
| §2.4 | `moved_source_distance`, `moved_target_distance` | Exact spatial distances after moving the second band. The common category array gives identical family counts. |

The mesh in `grid` uses `Fin k`, so its label i represents the paper's i+1. The ground space is ℝ, with the three band inclusions and injectivity proved in [Grid](../RareEventsOverview/Grid.lean). Outputs are measures with their evaluation σ-algebra. Dirac masses add with multiplicity. A shared shift is retained as a random coordinate, even if its distribution has atoms. The only parameter restrictions for the main estimate are a positive, c real and k a natural number at least a+|c|. In particular k is positive. Conversion to nonnegative real Poisson rates is justified by `rates`. The arcs are open at both ends.

## Supporting proofs in the library

The following declarations are built and included in the axiom audit. They are outside the sixteen direct comparisons.

* §1. [Starts](../RareEventsOverview/Starts.lean) counts the two oriented runs in L+1 bits, using the previous bit as the first coordinate, and checks the multiplicative identities. [Contraction](../RareEventsOverview/Contraction.lean) proves the supremum convention, deterministic contraction and contraction by a probability kernel.
* §§2.1–2.2. [Angles](../RareEventsOverview/Angles.lean) and [Table](../RareEventsOverview/Table.lean) place the cut and compute the lengths. [Cells](../RareEventsOverview/Cells.lean) and [Variation](../RareEventsOverview/Variation.lean) construct and transport the common mass. [Arrivals](../RareEventsOverview/Arrivals.lean) proves the Bernoulli–Poisson identity too.
* §§2.3–2.4. [Aggregate](../RareEventsOverview/Aggregate.lean) sums the three arrays. [Laws](../RareEventsOverview/Laws.lean) identifies their projections and yields the independent comparison. [SourceMoments](../RareEventsOverview/SourceMoments.lean) and [PoissonMoments](../RareEventsOverview/PoissonMoments.lean) prove the second-moment estimates, covariance, variance and joint generating function. [Voids](../RareEventsOverview/Voids.lean) handles the empty event and limits. [Bands](../RareEventsOverview/Bands.lean) proves the distance formula even for dependent category arrays.
* §§3.1–3.3. [Forcing](../RareEventsOverview/Forcing.lean) computes the conditional law on the whole pair for a countable environment and finite additive group. [Affine](../RareEventsOverview/Affine.lean) computes the compatible and inconsistent probabilities by rank and duality. [Examples](../RareEventsOverview/Examples.lean) checks prime factorizations, the two explicit tests on seven fair bits, the individual and joint counts, the combinatorial implication of an energy bound, and the initial-block equivalence and probability. The individual counts are 16 of 128 and the joint count is 4 of 128. The sample space excludes the irrelevant bit at 5. The assignment of bits to the displayed factorizations is visible in the test definitions. The general arithmetic interpretation of stacked windows belongs to the cited paper.
* §3.4. [Density](../RareEventsOverview/Density.lean) integrates the logarithmic density including its square. [PrimeIntensity](../RareEventsOverview/PrimeIntensity.lean) uses the prime number theorem for the actual half-open dyadic interval. [PoissonStability](../RareEventsOverview/PoissonStability.lean) proves continuity in TV and the transfer to mean 2τ given the quoted comparison of counts with the moving mean.
* §§3.5–4.1. [Cores](../RareEventsOverview/Cores.lean) proves the unique decomposition and the phase identity. [Channels](../RareEventsOverview/Channels.lean) proves reciprocal-height summability and the open spatial window test. [OverlapSeries](../RareEventsOverview/OverlapSeries.lean) proves the deterministic equivalence of the two overlap conditions, using eventual strict lower bounds at every level below τ for the extended liminf. The stochastic equivalence with approximation by a Poisson law is a cited result.
* §4.2. [Examples](../RareEventsOverview/Examples.lean) uses natural subtraction for the positive part of visible length. The record predicate is strict. The equality case retains the first holder.
* §4.3. [Clocks](../RareEventsOverview/Clocks.lean), [Shells](../RareEventsOverview/Shells.lean), [ClockLimits](../RareEventsOverview/ClockLimits.lean) and [Budget](../RareEventsOverview/Budget.lean) check the change of variables, floors and ceilings, two intensity expansions, duration equivalent, last-doubling fraction and all deterministic scale requirements. The hard-scale asymptotic is supplied externally. It implies the weaker two-sided bounds actually needed. The expository specialization uses information cost zero.

## What is invoked from the research articles

The [locator table](source-locators.csv) names exact files, version DOIs, printed pages and roles. No imported research theorem is introduced as a Lean axiom. Where a consequence depends on an external estimate, it has an explicit hypothesis, for example `dyadic_limit` and `hard_scale_comparison`. Some external results are quoted only in prose.

* [Long runs](https://doi.org/10.5281/zenodo.22872154) supplies private-prime constructions for the actual sequence, the number-theoretic bounds on relations and shifted energies, the signed field comparison, boundary and bulk estimates, and the deterministic hard scales.
* [Arithmetic clusters](https://doi.org/10.5281/zenodo.22877400) supplies the shrinking-target comparison on a mask, its joint smoothing argument, and the fixed-environment limit.
* [Moving prime environments](https://doi.org/10.5281/zenodo.22878806) supplies the stochastic overlap criterion, the profile and reconstruction theorems and their scope.
* [Records and scale flows](https://doi.org/10.5281/zenodo.22876520) supplies the observation and path limit theorems, including the Brownian history, topology and terminal occupation. Checking the parameters of an invocation leaves the process theorem in that paper.

Section 5 is a guide to those results. No claim is made that the survey project proves all four works, or that Lean has checked the correspondence between informal prose and the chosen definitions.
