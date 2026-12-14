module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Rare events in multiplicative sequences

The mathematical definitions are repeated verbatim in Challenge.lean.
Keeping them in a single module fixes the names of compiler-generated
proofs for numerals and instances in the two independent builds.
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

end
end RareEventsOverview
end
