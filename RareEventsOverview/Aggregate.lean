module

public import RareEventsOverview.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Aggregating counts and identifying their law
-/

namespace RareEventsOverview
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable section
@[expose] public section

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

end

public section

theorem poisson_zero : poissonMeasure 0 = Measure.dirac 0 := by
  apply Measure.ext_of_singleton
  intro n
  cases n with
  | zero => simp [poissonMeasure_singleton]
  | succ n => simp [poissonMeasure_singleton]

theorem poisson_sum (r : ℝ≥0) (k : ℕ) :
    (Measure.pi (fun _ : Fin k => poissonMeasure r)).map (fun x => ∑ i, x i) =
      poissonMeasure (k * r) := by
  induction k with
  | zero =>
    simp [Measure.map_const, poisson_zero]
  | succ k ih =>
    let μ := poissonMeasure r
    let m := Measure.pi (fun _ : Fin k => μ)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℕ) 0
    let S : (Fin k → ℕ) → ℕ := fun x => ∑ i, x i
    let A : ℕ × ℕ → ℕ := fun y => y.1 + y.2
    have hm : (Measure.pi (fun _ : Fin (k+1) => μ)).map e = μ.prod m :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => μ) 0).map_eq
    have he : (fun x : Fin (k+1) → ℕ => ∑ i, x i) = (A ∘ Prod.map id S) ∘ e := by
      funext x
      exact Fin.sum_univ_succAbove x 0
    have hs : Measurable S := measurable_of_countable _
    have ha : Measurable A := measurable_of_countable _
    have hp : (↑(k+1:ℕ) : ℝ≥0) * r = r + k*r := by push_cast; ring
    change m.map S = _ at ih
    rw [he, ← Measure.map_map (ha.comp (measurable_id.prodMap hs)) e.measurable,
      hm, ← Measure.map_map ha (measurable_id.prodMap hs),
      ← Measure.map_prod_map μ m measurable_id hs, Measure.map_id, ih, hp]
    exact poissonMeasure_conv_poissonMeasure _ _

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
  [Countable α] [Countable β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]

theorem split_arrays (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (k : ℕ) :
    (Measure.pi (fun _ : Fin k => μ.prod ν)).map
      (fun x => (fun i => (x i).1, fun i => (x i).2)) =
    (Measure.pi (fun _ : Fin k => μ)).prod (Measure.pi (fun _ : Fin k => ν)) := by
  apply Measure.ext_of_singleton
  rintro ⟨x,y⟩
  have he : (fun z : Fin k → α × β => (fun i => (z i).1, fun i => (z i).2)) ⁻¹' {(x,y)} =
      {fun i => (x i,y i)} := by
    ext z
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl⟩
      rfl
    · rintro rfl
      exact ⟨rfl,rfl⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),he,
    ← singleton_prod_singleton, Measure.prod_prod, Measure.pi_singleton,
    Measure.pi_singleton, Measure.pi_singleton, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [← singleton_prod_singleton, Measure.prod_prod]

theorem separate_maps {γ δ : Type} [MeasurableSpace γ] [MeasurableSpace δ]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (k : ℕ) (f : (Fin k → α) → γ) (g : (Fin k → β) → δ) :
    (Measure.pi (fun _ : Fin k => μ.prod ν)).map
      (fun x => (f (fun i => (x i).1), g (fun i => (x i).2))) =
    ((Measure.pi (fun _ : Fin k => μ)).map f).prod
      ((Measure.pi (fun _ : Fin k => ν)).map g) := by
  rw [Measure.map_prod_map _ _ (measurable_of_countable f) (measurable_of_countable g),
    ← split_arrays, Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

theorem poisson_scaled_sum {s : ℝ} (hs : 0 ≤ s) {k : ℕ} (hk : 0 < (k:ℝ)) :
    (Measure.pi (fun _ : Fin k => poissonMeasure (s/k).toNNReal)).map (fun x => ∑ i, x i) =
      poissonMeasure s.toNNReal := by
  rw [poisson_sum]
  congr 1
  apply NNReal.eq
  rw [NNReal.coe_mul,NNReal.coe_natCast, Real.coe_toNNReal _ (div_nonneg hs hk.le),
    Real.coe_toNNReal _ hs, mul_div_cancel₀ _ hk.ne']

theorem aggregate_law {a c : ℝ} {k : ℕ} (ha : 0 < a) (hk : a+|c| ≤ k) :
    (Measure.pi (fun _ : Fin k => target a c k)).map aggregate = combined a c := by
  obtain ⟨ht,hle,_⟩ := overlap_bounds ha.le c
  have hk' := (rates ha hk).1
  let s := a-overlap a c
  let t := overlap a c
  let μ := poissonMeasure (s/k).toNNReal
  let ν := poissonMeasure (t/k).toNNReal
  let S : (Fin k → ℕ) → ℕ := fun x => ∑ i, x i
  let D : (Fin k → ℕ × ℕ) → ℕ × ℕ :=
    fun x => (∑ i, (x i).1, ∑ i, (x i).2)
  have he : (Measure.pi (fun _ : Fin k => μ)).map S = poissonMeasure s.toNNReal :=
    poisson_scaled_sum (sub_nonneg.mpr hle) hk'
  have hf : (Measure.pi (fun _ : Fin k => ν)).map S = poissonMeasure t.toNNReal :=
    poisson_scaled_sum ht hk'
  have hg : (Measure.pi (fun _ : Fin k => μ.prod ν)).map D =
      (poissonMeasure s.toNNReal).prod (poissonMeasure t.toNNReal) :=
    (separate_maps μ ν k S S).trans (by rw [he,hf])
  exact (separate_maps μ (μ.prod ν) k S D).trans (by rw [he,hg]; rfl)

/-- Every function of the aggregate triples has the finite-k approximation. -/
theorem aggregate_readout {δ : Type} [MeasurableSpace δ] {a c : ℝ} {k : ℕ}
    (π : Measure UnitAddCircle) [IsProbabilityMeasure π] (ha : 0 < a) (hk : a+|c| ≤ k)
    (f : ℕ × ℕ × ℕ → δ) :
    variation ((π.prod (uniformArray k)).map (fun u => f (aggregate (observed a c k u))))
      ((combined a c).map f) ≤ errorBound a c k := by
  rw [← aggregate_law ha hk, Measure.map_map (measurable_of_countable f)
    (measurable_of_countable _)]
  exact marginal_readout π ha hk (f ∘ aggregate)

theorem counts_comparison {a c : ℝ} {k : ℕ}
    (π : Measure UnitAddCircle) [IsProbabilityMeasure π] (ha : 0 < a) (hk : a+|c| ≤ k) :
    variation (pairSource a c k π) (pairLimit a c) ≤ errorBound a c k ∧
    variation (pointSource a c k π) (pointLimit a c) ≤ errorBound a c k :=
  ⟨aggregate_readout π ha hk offspring,aggregate_readout π ha hk points⟩

end
end
end RareEventsOverview
