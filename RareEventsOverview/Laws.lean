module

public import RareEventsOverview.Aggregate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Marginals, Hermite totals, and the independent field
-/

namespace RareEventsOverview
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable section
@[expose] public section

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

end

public section

instance separateProbability (u : ℝ) : IsProbabilityMeasure (separate u) := by
  unfold separate
  infer_instance

instance combinedProbability (a c : ℝ) : IsProbabilityMeasure (combined a c) :=
  tripleProbability _ _

instance gridTargetProbability (a c : ℝ) (k : ℕ) : IsProbabilityMeasure (gridTarget a c k) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance

instance clusterProbability (a c : ℝ) (k : ℕ) :
    IsProbabilityMeasure ((target a c k).map offspring) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance

instance pointLimitProbability (a c : ℝ) : IsProbabilityMeasure (pointLimit a c) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance

instance pairLimitProbability (a c : ℝ) : IsProbabilityMeasure (pairLimit a c) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance

theorem triple_marginals {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (triple s t).map (fun x => (offspring x).1) = poissonMeasure (s+t).toNNReal ∧
    (triple s t).map (fun x => (offspring x).2) = poissonMeasure (s+t).toNNReal := by
  let μ := poissonMeasure s.toNNReal
  let ν := poissonMeasure t.toNNReal
  let A : ℕ × ℕ → ℕ := fun x => x.1 + x.2
  have hadd : (μ.prod ν).map A = poissonMeasure (s+t).toNNReal := by
    rw [Real.toNNReal_add hs ht]
    exact poissonMeasure_conv_poissonMeasure _ _
  have hx : (μ.prod (μ.prod ν)).map (Prod.map id Prod.snd) = μ.prod ν := by
    rw [← Measure.map_prod_map μ (μ.prod ν) measurable_id measurable_snd,
      Measure.map_id, Measure.map_snd_prod,measure_univ,one_smul]
  have hy : (μ.prod (μ.prod ν)).map Prod.snd = μ.prod ν := by
    rw [Measure.map_snd_prod,measure_univ,one_smul]
  constructor
  · rw [← hadd,← hx,Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    rfl
  · rw [← hadd,← hy,Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    rfl

theorem marginal_laws {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    (pairLimit a c).map Prod.fst = poissonMeasure a.toNNReal ∧
    (pairLimit a c).map Prod.snd = poissonMeasure a.toNNReal := by
  obtain ⟨hb,hba,_⟩ := overlap_bounds ha c
  have h := triple_marginals (sub_nonneg.mpr hba) hb
  rw [sub_add_cancel] at h
  simp only [pairLimit,Measure.map_map measurable_fst (measurable_of_countable offspring),
    Measure.map_map measurable_snd (measurable_of_countable offspring)]
  exact h

theorem triple_hermite {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    (triple s t).map points = hermite (2*s) t := by
  let μ := poissonMeasure s.toNNReal
  let ν := poissonMeasure t.toNNReal
  let A : ℕ × ℕ → ℕ := fun x => x.1+x.2
  let B : ℕ × ℕ → ℕ := fun x => x.1+2*x.2
  have h : (μ.prod μ).map A = poissonMeasure (2*s).toNNReal := by
    rw [two_mul,Real.toNNReal_add hs hs]
    exact poissonMeasure_conv_poissonMeasure _ _
  have he : (μ.prod (μ.prod ν)).map points =
      (((μ.prod μ).map A).prod ν).map B := by
    rw [← (measurePreserving_prodAssoc μ μ ν).map_eq,
      Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    have hi := Measure.map_prod_map (μ.prod μ) ν (measurable_of_countable A) measurable_id
    rw [Measure.map_id] at hi
    rw [hi,Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    congr 1
    funext x
    change x.1.1 + x.2 + (x.1.2 + x.2) = (x.1.1+x.1.2)+2*x.2
    omega
  rw [h] at he
  exact he

theorem hermite_law {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    pointLimit a c = hermite (2*a - 2*overlap a c) (overlap a c) := by
  rw [← mul_sub]
  exact triple_hermite (sub_nonneg.mpr (overlap_bounds ha c).2.1) _

/-- A common part obtained by leaving the extra Poisson component empty. -/
theorem poisson_lower {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ENNReal.ofReal (Real.exp (-t)) • poissonMeasure s.toNNReal ≤
      poissonMeasure (s+t).toNNReal := by
  apply le_of_singletons
  intro n
  rw [smul_apply, smul_eq_mul,poissonMeasure_singleton,poissonMeasure_singleton,
    Real.coe_toNNReal s hs, Real.coe_toNNReal _ (add_nonneg hs ht),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  rw [show -(s+t) = -t + -s by ring,Real.exp_add,← mul_div_assoc,← mul_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs (le_add_of_nonneg_right ht) _)
      (by positivity)) (by positivity)

theorem base_to_independent {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ENNReal.ofReal (Real.exp (-2*t)) • separate s ≤ separate (s+t) := by
  have h := Measure.prod_mono (poisson_lower hs ht) (poisson_lower hs ht)
  rw [Measure.prod_smul_right,Measure.prod_smul_left,smul_smul,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,show -t+-t = -2*t by ring] at h
  exact h

theorem base_to_cluster {s t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (Real.exp (-2*t)) • separate s ≤ (triple s t).map offspring := by
  apply le_of_singletons
  rintro ⟨i,j⟩
  have hm : {(i,j,0)} ⊆ offspring ⁻¹' {(i,j)} := by simp [offspring]
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  refine le_trans ?_ (measure_mono hm)
  rw [smul_apply,smul_eq_mul,separate,← singleton_prod_singleton,Measure.prod_prod,
    triple,← singleton_prod_singleton, Measure.prod_prod,
    ← singleton_prod_singleton,Measure.prod_prod,poissonMeasure_singleton _ 0,
    Real.coe_toNNReal t ht]
  simp only [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one]
  rw [mul_comm (ENNReal.ofReal _), ← mul_assoc]
  apply mul_le_mul_right
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))

theorem cluster_grid_eq (a c : ℝ) (k : ℕ) :
    gridTarget a c k =
      (Measure.pi (fun _ : Fin k => (target a c k).map offspring)).map (scatter 2) := by
  have h := Measure.pi_map_pi (μ := fun _ : Fin k => target a c k)
    (f := fun _ => offspring) (fun _ => (measurable_of_countable _).aemeasurable)
  rw [← h,Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

/-- Replacing double arrivals by separate counts costs at most 1−exp(−2b). -/
theorem deficit_bound {a c : ℝ} {k : ℕ} (ha : 0 < a) (hk : a+|c| ≤ k) :
    variation (gridTarget a c k) (independentGrid a k) ≤ 1 - Real.exp (-2*overlap a c) := by
  obtain ⟨hp,hs,ht,_⟩ := rates ha hk
  have he : singleRate a c k + sharedRate a c k = a/k := by
    rw [singleRate,sharedRate,← add_div,sub_add_cancel]
  have h₂ := base_to_independent hs ht
  rw [he] at h₂
  have h₁ : ENNReal.ofReal (Real.exp (-2*sharedRate a c k)) • separate (singleRate a c k) ≤
      (target a c k).map offspring := base_to_cluster ht
  have hv := power_common k h₁ h₂ (measurable_of_countable (@scatter 2 k))
  rw [measureReal_def, smul_apply, measure_univ,smul_eq_mul, mul_one,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_natCast_mul,
    show (k:ℝ)*(-2*sharedRate a c k) = -2*overlap a c by
      unfold sharedRate
      field_simp] at hv
  rw [cluster_grid_eq]
  exact hv

/-- Independent Poisson approximation, with the original intensity at every point. -/
theorem independent_bound {a c : ℝ} {k : ℕ}
    (π : Measure UnitAddCircle) [IsProbabilityMeasure π] (ha : 0 < a) (hk : a+|c| ≤ k) :
    variation (gridSource a c k π) (independentGrid a k) ≤
      errorBound a c k + (1 - Real.exp (-2*overlap a c)) :=
  (variation_triangle _ (gridTarget a c k) _).trans
    (add_le_add (grid_comparison π ha hk).1 (deficit_bound ha hk))

end
end
end RareEventsOverview
