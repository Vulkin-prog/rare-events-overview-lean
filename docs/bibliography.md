# Literature review for the revised exposition

Search and source checks on 14 December 2026. The aim was to credit prior constructions, check the convention for variation, and identify which estimates actually enter the exposition. There is no priority claim for the scalar identity, multivariate Poisson approximation, the bivariate Poisson distribution or the Hermite law.

## What was searched

OpenAlex returned results for six searches. Crossref's bibliographic index returned results for searches 1, 3 and 5 and HTTP 429 for the other three. Direct DOI metadata checks were made separately.

1. bivariate Poisson distribution Hermite sum correlated counts
2. multivariate Poisson approximation point process total variation Le Cam coupling Bernoulli sharp
3. rare patterns random completely multiplicative functions long runs lattice Poisson records
4. marked point process approximation compound Poisson cluster process multivariate cells
5. Poisson multinomial approximation total variation Roos categorical
6. records geometric random variables Brownian functional limit lattice

The comparison retained sources on the same objects and followed references in the open texts. Keyword results about unrelated Brownian processes and regression models have no evidential role. This was a targeted search. It cannot certify priority or the absence of another proof.

## Comparisons and changes

| Source consulted | Checked passage and use |
|---|---|
| [Le Cam, 1960](https://msp.org/pjm/1960/10-4/pjm-v10-n4-p11-s.pdf) | Proposition 1 estimates the norm of the error for a sum of independent Bernoulli variables. Its factor two comes from the norm convention. The paper now locates the estimate and gives a self-contained argument on category vectors. |
| [Novak, 2019, author version 2](https://arxiv.org/abs/1901.01847v2), [journal](https://doi.org/10.1214/18-PS318) | Section 2.1, equations (25), (26) and (25′). The single Bernoulli distance and vector-to-sum argument are explicit. Added next to the proof, with the scalar identity credited. |
| [Roos, 2017, author version 2](https://arxiv.org/abs/1509.04167v2), [journal](https://doi.org/10.30757/ALEA.v14-19) | Section 1.4.2, equation (1.5) gives the generalized multinomial bound and credits Franken. Labelling each coordinate by site and category recovers the array bound in the exposition. The product estimate retains the single-site common mass. No optimality across parameters is asserted. The attribution to Franken is via Roos. The journal's site returned HTTP 400, so the equation number refers explicitly to the author version. |
| [Inouye, Yang, Allen and Ravikumar, open manuscript](https://pmc.ncbi.nlm.nih.gov/articles/PMC5624559/), [journal](https://doi.org/10.1002/wics.1398) | “Multivariate Poisson Distribution”, especially the representation preceding (2). The latent shared Poisson count generates both marginals. The model in the exposition is the symmetric case. Added with the count formula. |
| [Last and Penrose, author version dated 21 August 2017](https://stoch.math.kit.edu/img/Last/lastpenrose2017.pdf) | Theorems 5.1 and 5.6 on mapping and marking. A cluster with two offspring requires a sum of point masses. A process with independent Poisson counts on atomic support can have multiplicities. |
| [Chenavier and Otto, author version](https://arxiv.org/abs/2310.15009v1), [2025 journal record](https://doi.org/10.1214/25-AAP2180) | Considered as a recent comparison. Their starting point is a stabilizing statistic of a β-mixing process and the compound approximation uses a Wasserstein metric. The finite-site calculation here uses independent categorical trials and TV. It imports no bound from that paper. |
| [Erdős, Ivić and Pomerance, 1986](https://math.dartmouth.edu/~carlp/PDF/54.pdf) | The classical sum concerns reciprocals of the ordinary largest prime factor. The selected odd-valuation pivot requires a further square-part argument in the Long runs companion. Preserved this distinction. |
| [Cilleruelo and Garaev, author version 2](https://arxiv.org/abs/1007.1526v2) | Lemma 4 gives subpolynomial counting for a nonsquare Pell coefficient at polynomial heights. The paper uses this as context for the partner estimate. The arithmetic assembly remains in Long runs. |

Crossref metadata matched the title, journal, year and DOI of [Arratia, Goldstein and Gordon](https://doi.org/10.1214/ss/1177012015), [Gordon, Schilling and Waterman](https://doi.org/10.1007/BF00699107) and [Kemp and Kemp](https://doi.org/10.1093/biomet/52.3-4.381). These citations identify the method, its independent-run context and the distribution name. No theorem from those three papers is used as a premise of the Lean proof. Full-text review of all three is not claimed.

## Checks of the four research sources

The [six PDF digests](locator-sources.json) match the Zenodo release metadata. The two PDFs for Long runs were read from [the author's public Git revision](https://github.com/Vulkin-prog/paper-c-lean/tree/b9fa9ba490f201b408a302a86f1594ee620b228b/manuscripts/paper-c) when the direct Zenodo download returned 503. Their bytes match the two MD5 digests advertised by Zenodo. The [locator check](../scripts/check_locators.py) verifies the SHA-256 digests and 41 printed headings.

* Long runs, Theorem 1.1 uses all signed excess marks at starts in the half-open dyadic interval, with the exact moving intensity. The displayed convergence follows from its stated uniform bound. Theorem 1.2 has a separate vanishing-intensity regime.
* Arithmetic clusters, Theorem 3.1 retains masks and exact marks. In its notation one may take θ = 1/2 and any fixed κ strictly between zero and β₂(1/2), for example half that value. This gives the existential exponent depending on K₂ used in the exposition. Uniformity includes masks and the allowed targets and densities. Count projection and averaging transmit the bound. The moving mean must be computed before taking the limit.
* Moving prime environments, Theorems 3.1, 8.4, 10.1 and 12.2 distinguish convergence of the corrected count, deterministic interval profiles, interior windows and fully marked laws. The arithmetic set of exceptional primes stays fixed. The deterministic summability and window calculations were checked separately.
* Records and scale flows, Input 2.1 and Theorems 2.3–2.4 require (2.1), (2.4), (2.7), (2.11) and (2.12). The chosen event is the whole space, giving zero information cost. The horizon is M−L, and actual queried prefixes have the additional unit. The terminal occupation assertion is a subsequential statement with another observation interval.
