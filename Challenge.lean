module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Rare events in multiplicative sequences

This independent statement file uses Mathlib only. Each advertised
statement has its complete proof in Solution and the research library.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section

namespace RareEventsOverview
@[expose] public section
variable {α : Type} [MeasurableSpace α]

/-- The angular overlap before rescaling by the number of germs. -/
def overlap (a c : ℝ) : ℝ := max (a - |c|) 0

/-- The real representative in the fundamental domain (−1/2,1/2]. -/
def angle (x : UnitAddCircle) : ℝ := (AddCircle.equivIoc 1 (-1/2) x).val

/-- An open arc using the representative in (−1/2,1/2]. -/
def arc (l u : ℝ) : Set UnitAddCircle := angle ⁻¹' Ioo l u

/-- The actual two indicators, retained as counts of the three active
categories (first only, second only, both). The origin means no hit. -/
def category (r d : ℝ) (x : UnitAddCircle) : ℕ × ℕ × ℕ := by
  classical
  exact if x ∈ arc (-r) r then
      if x + (d : UnitAddCircle) ∈ arc (-r) r then (0,0,1) else (1,0,0)
    else if x + (d : UnitAddCircle) ∈ arc (-r) r then (0,1,0) else (0,0,0)

/-- Source category law of one germ with radius a/(2k) and offset c/k. -/
def source (a c : ℝ) (k : ℕ) : Measure (ℕ × ℕ × ℕ) :=
  (volume : Measure UnitAddCircle).map (category (a/(2*k)) (c/k))

/-- Per-germ rate of either single-hit category. -/
def singleRate (a c : ℝ) (k : ℕ) := (a-overlap a c)/k

/-- Per-germ rate of simultaneous hits. -/
def sharedRate (a c : ℝ) (k : ℕ) := overlap a c/k

/-- Probability of at least one hit at a germ, on the stated scales. -/
def active (a c : ℝ) (k : ℕ) := (2*a-overlap a c)/k

/-- Total variation distance in the probability convention. -/
def variation (μ ν : Measure α) : ℝ := tvDist μ ν / 2

/-- One independent triple of Poisson counts with rates s, s, t. -/
def triple (s t : ℝ) : Measure (ℕ × ℕ × ℕ) :=
  (poissonMeasure s.toNNReal).prod
    ((poissonMeasure s.toNNReal).prod (poissonMeasure t.toNNReal))

/-- The categorical target for one grid location. -/
def target (a c : ℝ) (k : ℕ) := triple (singleRate a c k) (sharedRate a c k)

/-- Exact one-coordinate loss at activation probability q. -/
def loss (q : ℝ) := q * (1 - Real.exp (-q))

/-- Independent repetition of the one-coordinate common mass. -/
def errorBound (a c : ℝ) (k : ℕ) := 1 - (1 - loss (active a c k)) ^ k

/-- The probability space of the k independent uniform inputs. -/
def uniformArray (k : ℕ) := Measure.pi (fun _ : Fin k => (volume : Measure UnitAddCircle))

/-- The array of actual category counts in the presence of the shared shift. -/
def observed (a c : ℝ) (k : ℕ) (u : UnitAddCircle × (Fin k → UnitAddCircle)) :
    Fin k → ℕ × ℕ × ℕ :=
  fun i => category (a/(2*k)) (c/k) (u.2 i + u.1)

/-- First spatial band, with index i starting at zero. -/
def grid {k : ℕ} (i : Fin k) : ℝ := 1/4 + ((i.val:ℝ) + 1/2)/(12*k)

/-- A category triple emits a pair of point counts. -/
def offspring (x : ℕ × ℕ × ℕ) : ℕ × ℕ := (x.1 + x.2.2, x.2.1 + x.2.2)

/-- The output measure, keeping multiplicities. Set d = 2 for the original
two bands and d = 3 for the displaced second band. -/
def scatter (d : ℝ) {k : ℕ} (x : Fin k → ℕ × ℕ) : Measure ℝ :=
  ∑ i, ((x i).1 • Measure.dirac (grid i) + (x i).2 • Measure.dirac (d * grid i))

/-- The actual map from triples to the two bands of the paper. -/
def emit {k : ℕ} (x : Fin k → ℕ × ℕ × ℕ) := scatter 2 (offspring ∘ x)

/-- Marginal spatial law of the angular model. -/
def gridSource (a c : ℝ) (k : ℕ) (π : Measure UnitAddCircle) :=
  (π.prod (uniformArray k)).map (fun u => emit (observed a c k u))

/-- Joint spatial law with the shift kept in the observation. -/
def gridJoint (a c : ℝ) (k : ℕ) (π : Measure UnitAddCircle) :=
  (π.prod (uniformArray k)).map (fun u => (u.1, emit (observed a c k u)))

/-- Independent Poisson categories at each germ, with the same offspring rule. -/
def gridTarget (a c : ℝ) (k : ℕ) :=
  (Measure.pi (fun _ : Fin k => target a c k)).map emit

/-- Coordinatewise sum of the three arrival counts over all sites. -/
def aggregate {k : ℕ} (x : Fin k → ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (∑ i, (x i).1, ∑ i, (x i).2.1, ∑ i, (x i).2.2)

/-- The two observed counts, which also count points in the two spatial bands. -/
def pairCounts {k : ℕ} (x : Fin k → ℕ × ℕ × ℕ) := offspring (aggregate x)

/-- Total number of emitted points. -/
def points (x : ℕ × ℕ × ℕ) := (offspring x).1 + (offspring x).2

/-- Limiting category counts, with means a−b, a−b and b. -/
def combined (a c : ℝ) := triple (a-overlap a c) (overlap a c)

/-- Limiting bivariate Poisson law on the two band counts. -/
def pairLimit (a c : ℝ) := (combined a c).map offspring

/-- Limiting law of the total point count. -/
def pointLimit (a c : ℝ) := (combined a c).map points

/-- Marginal source law of the two band counts. -/
def pairSource (a c : ℝ) (k : ℕ) (π : Measure UnitAddCircle) :=
  (π.prod (uniformArray k)).map (fun u => pairCounts (observed a c k u))

/-- Marginal source law of the total point count. -/
def pointSource (a c : ℝ) (k : ℕ) (π : Measure UnitAddCircle) :=
  (π.prod (uniformArray k)).map (fun u => points (aggregate (observed a c k u)))

/-- Independent Poisson counts on the two grid points, each of mean u. -/
def separate (u : ℝ) :=
  (poissonMeasure u.toNNReal).prod (poissonMeasure u.toNNReal)

/-- Independent Poisson counts of the original intensity, including multiplicity. -/
def independentGrid (a : ℝ) (k : ℕ) :=
  (Measure.pi (fun _ : Fin k => separate (a/k))).map (scatter 2)

/-- A Hermite count is the sum of an independent Poisson variable and twice another. -/
def hermite (s t : ℝ) :=
  ((poissonMeasure s.toNNReal).prod (poissonMeasure t.toNNReal)).map
    (fun x => x.1 + 2*x.2)

/-- Add independently over k sites. -/
def sumSites {α : Type} (k : ℕ) (f : α → ℝ) (x : Fin k → α) := ∑ i, f (x i)

/-- Number of arrivals at one site, before the offspring map. -/
def arrivals (x : ℕ × ℕ × ℕ) := x.1+x.2.1+x.2.2

/-- One if the site is occupied, zero otherwise. -/
def occupied : ℕ × ℕ × ℕ → ℝ :=
  ({(0,0,0)}ᶜ : Set (ℕ × ℕ × ℕ)).indicator 1

/-- The second population moves from the second band to the third. -/
def moved {k : ℕ} (x : Fin k → ℕ × ℕ × ℕ) := scatter 3 (offspring ∘ x)

/-- The same displacement in the original angular model. -/
def movedSource (a c : ℝ) (k : ℕ) (π : Measure UnitAddCircle) :=
  (π.prod (uniformArray k)).map (fun u => moved (observed a c k u))

/-- The displaced spatial comparison law. -/
def movedTarget (a c : ℝ) (k : ℕ) :=
  (Measure.pi (fun _ : Fin k => target a c k)).map moved

/-- The four category probabilities of the two arcs. -/
theorem Results.source_table {a c : ℝ} {k : ℕ} (ha : 0 < a) (hk : a+|c| ≤ k) :
    (source a c k).real {(0,0,0)} = 1-active a c k ∧
    (source a c k).real {(1,0,0)} = singleRate a c k ∧
    (source a c k).real {(0,1,0)} = singleRate a c k ∧
    (source a c k).real {(0,0,1)} = sharedRate a c k := by sorry

/-- The shared random shift is independent of the full array. -/
theorem Results.observed_joint_law (a c : ℝ) (k : ℕ) (π : Measure UnitAddCircle) :
    (π.prod (uniformArray k)).map (fun u => (u.1,observed a c k u)) =
      π.prod (Measure.pi (fun _ : Fin k => source a c k)) := by sorry

/-- Exact variation of the three arrival counts at one site. -/
theorem Results.one_distance {a c : ℝ} {k : ℕ} (ha : 0 < a) (hk : a+|c| ≤ k) :
    variation (source a c k) (target a c k) = loss (active a c k) := by sorry

/-- Every measurable readout enjoys the product bound, even if it depends on H. -/
theorem Results.joint_readout {β : Type} [MeasurableSpace β] {a c : ℝ} {k : ℕ}
    (π : Measure UnitAddCircle) [IsProbabilityMeasure π] (ha : 0 < a) (hk : a+|c| ≤ k)
    {f : UnitAddCircle × (Fin k → ℕ × ℕ × ℕ) → β} (hf : Measurable f) :
    variation ((π.prod (uniformArray k)).map (fun u => f (u.1,observed a c k u)))
      ((π.prod (Measure.pi (fun _ : Fin k => target a c k))).map f) ≤ errorBound a c k := by sorry

/-- Proposition 2.1 with the larger parameter range and the product bound. -/
theorem Results.grid_comparison {a c : ℝ} {k : ℕ} (π : Measure UnitAddCircle) [IsProbabilityMeasure π]
    (ha : 0 < a) (hk : a+|c| ≤ k) :
    variation (gridSource a c k π) (gridTarget a c k) ≤ errorBound a c k ∧
    variation (gridJoint a c k π) (π.prod (gridTarget a c k)) ≤ errorBound a c k ∧
    errorBound a c k ≤ (2*a-overlap a c)^2/k := by sorry

/-- The same comparison for the pair of band totals and for their sum. -/
theorem Results.counts_comparison {a c : ℝ} {k : ℕ}
    (π : Measure UnitAddCircle) [IsProbabilityMeasure π] (ha : 0 < a) (hk : a+|c| ≤ k) :
    variation (pairSource a c k π) (pairLimit a c) ≤ errorBound a c k ∧
    variation (pointSource a c k π) (pointLimit a c) ≤ errorBound a c k := by sorry

/-- The joint and total count laws converge in variation. -/
theorem Results.count_convergence {a : ℝ} (ha : 0 < a) (c : ℝ)
    (π : Measure UnitAddCircle) [IsProbabilityMeasure π] :
    Tendsto (fun k => variation (pairSource a c k π) (pairLimit a c)) atTop (𝓝 0) ∧
    Tendsto (fun k => variation (pointSource a c k π) (pointLimit a c)) atTop (𝓝 0) := by sorry

/-- Each marginal of the limiting pair is Poisson. -/
theorem Results.marginal_laws {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    (pairLimit a c).map Prod.fst = poissonMeasure a.toNNReal ∧
    (pairLimit a c).map Prod.snd = poissonMeasure a.toNNReal := by sorry

/-- The full point count has a Hermite limit. -/
theorem Results.hermite_law {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    pointLimit a c = hermite (2*a - 2*overlap a c) (overlap a c) := by sorry

/-- Additional cost of removing the sharing while keeping point intensity. -/
theorem Results.independent_bound {a c : ℝ} {k : ℕ}
    (π : Measure UnitAddCircle) [IsProbabilityMeasure π] (ha : 0 < a) (hk : a+|c| ≤ k) :
    variation (gridSource a c k π) (independentGrid a k) ≤
      errorBound a c k + (1 - Real.exp (-2*overlap a c)) := by sorry

/-- The expected numbers of arrivals and of occupied sites are different. -/
theorem Results.target_occupancy {a c : ℝ} {k : ℕ} (ha : 0 < a) (hk : a+|c| ≤ k) :
    (∫ x, (arrivals (aggregate x):ℝ) ∂Measure.pi (fun _ : Fin k => target a c k)) =
      2*a-overlap a c ∧
    (∫ x, sumSites k occupied x ∂Measure.pi (fun _ : Fin k => target a c k)) =
      k * (1-Real.exp (-active a c k)) ∧
    (k:ℝ) * (1-Real.exp (-active a c k)) < 2*a-overlap a c := by sorry

/-- Exact void probability at finite k. -/
theorem Results.source_void {a c : ℝ} {k : ℕ} (π : Measure UnitAddCircle)
    [IsProbabilityMeasure π] (ha : 0 < a) (hk : a+|c| ≤ k) :
    (pointSource a c k π).real {0} = (1 - active a c k)^k := by sorry

/-- The distance to a fixed reference measure has a limit. -/
theorem Results.reference_convergence {a : ℝ} (ha : 0 < a) (c : ℝ)
    (π : Measure UnitAddCircle) [IsProbabilityMeasure π] (ν : Measure ℕ) :
    Tendsto (fun k => variation (pointSource a c k π) ν) atTop
      (𝓝 (variation (pointLimit a c) ν)) := by sorry

/-- The void event detects a positive gap when there is sharing. -/
theorem Results.wrong_reference {a : ℝ} (ha : 0 < a) (c : ℝ)
    (π : Measure UnitAddCircle) [IsProbabilityMeasure π] :
    Real.exp (-2*a)*(Real.exp (overlap a c)-1) ≤
      liminf (fun k => variation (pointSource a c k π) (poissonMeasure (2*a).toNNReal)) atTop := by sorry

/-- Exact effect of relocating the second band in the original model. -/
theorem Results.moved_source_distance {a c : ℝ} {k : ℕ} (π : Measure UnitAddCircle)
    [IsProbabilityMeasure π] (ha : 0 < a) (hk : a+|c| ≤ k) :
    variation (gridSource a c k π) (movedSource a c k π) = 1 - (1-a/k)^k := by sorry

/-- The same effect under Poissonization. -/
theorem Results.moved_target_distance {a c : ℝ} {k : ℕ} (ha : 0 < a) (hk : a+|c| ≤ k) :
    variation (gridTarget a c k) (movedTarget a c k) = 1 - Real.exp (-a) := by sorry

end
end RareEventsOverview
end
