module

public import RareEventsOverview.Arrivals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# An exact distance for the displacement of a band

The total variation between the two spatial configurations is exactly
the probability of at least one second-family hit. The result holds
for every probability law on arrays of triples.
-/

namespace RareEventsOverview
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable section
@[expose] public section

/-- The second population moves from the second band to the third. -/
def moved {k : ℕ} (x : Fin k → ℕ × ℕ × ℕ) := scatter 3 (offspring ∘ x)

/-- Width-1/6 band occupied by the second population before the move. -/
def middleBand := Ioo (1/2:ℝ) (2/3)

/-- The displaced spatial comparison law. -/
def movedTarget (a c : ℝ) (k : ℕ) :=
  (Measure.pi (fun _ : Fin k => target a c k)).map moved

/-- The same displacement in the original angular model. -/
def movedSource (a c : ℝ) (k : ℕ) (π : Measure UnitAddCircle) :=
  (π.prod (uniformArray k)).map (fun u => moved (observed a c k u))

end

public section

theorem band_values {k : ℕ} (x : Fin k → ℕ × ℕ × ℕ) :
    emit x (Ioo (1/4) (1/3)) = (pairCounts x).1 ∧
    moved x (Ioo (1/4) (1/3)) = (pairCounts x).1 ∧
    emit x middleBand = (pairCounts x).2 ∧
    moved x middleBand = 0 ∧
    moved x (Ioo (3/4) 1) = (pairCounts x).2 := by
  have he : (pairCounts x).1 = ∑ i, (offspring (x i)).1 := by
    simp [pairCounts,aggregate,offspring,Finset.sum_add_distrib]
  have hf : (pairCounts x).2 = ∑ i, (offspring (x i)).2 := by
    simp [pairCounts,aggregate,offspring,Finset.sum_add_distrib]
  simp only [he,hf,emit,moved,scatter,Function.comp_apply,sum_apply,
    Nat.cast_sum,add_apply,smul_apply,nsmul_eq_mul, middleBand]
  have h : ∀ i : Fin k, 2 * grid i ∉ Ioo (1/4:ℝ) (1/3) ∧
      3 * grid i ∉ Ioo (1/4:ℝ) (1/3) ∧ grid i ∉ middleBand ∧
      3 * grid i ∉ middleBand ∧ grid i ∉ Ioo (3/4:ℝ) 1 := by
    intro i
    obtain ⟨⟨_,u⟩,⟨v,_⟩,⟨w,_⟩⟩ := grid_band i
    exact ⟨fun ⟨_,h'⟩ => by linarith, fun ⟨_,h'⟩ => by linarith,
      fun ⟨h',_⟩ => by linarith, fun ⟨_,h'⟩ => by linarith, fun ⟨h',_⟩ => by linarith⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    try apply Finset.sum_eq_zero
    try apply Finset.sum_congr rfl
    intro i _
    obtain ⟨h1,h2,h3,h4,h5⟩ := h i
    obtain ⟨ha,hb,hc⟩ := grid_band i
    unfold middleBand at h3 h4
    simp only [Measure.dirac_apply,indicator_of_mem ha,indicator_of_mem hb,indicator_of_mem hc,
      indicator_of_notMem h1,indicator_of_notMem h2,indicator_of_notMem h3,indicator_of_notMem h4,
      indicator_of_notMem h5,Pi.one_apply,mul_one,mul_zero,zero_add,add_zero]

theorem unoccupied_iff {k : ℕ} (x : Fin k → ℕ × ℕ × ℕ) :
    (pairCounts x).2 = 0 ↔ ∀ i, (offspring (x i)).2 = 0 := by
  have hf : (pairCounts x).2 = ∑ i, (offspring (x i)).2 := by
    simp [pairCounts,aggregate,offspring,Finset.sum_add_distrib]
  rw [hf,Finset.sum_eq_zero_iff_of_nonneg (by intros;omega)]
  simp

/-- The exact spatial distance holds even for dependent sites. -/
theorem move_variation {k : ℕ} (μ : Measure (Fin k → ℕ × ℕ × ℕ)) [IsProbabilityMeasure μ] :
    variation (μ.map emit) (μ.map moved) = 1 - μ.real {x | (pairCounts x).2 = 0} := by
  let s := {x : Fin k → ℕ × ℕ × ℕ | (pairCounts x).2 = 0}
  let b := {m : Measure ℝ | m middleBand = 0}
  have hs : MeasurableSet s := Set.to_countable s |>.measurableSet
  have hb : MeasurableSet b := (Measure.measurable_coe (s := middleBand) measurableSet_Ioo)
    (measurableSet_singleton 0)
  have he : Measurable (@emit k) := measurable_of_countable _
  have hm : Measurable (@moved k) := measurable_of_countable _
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) he.aemeasurable).mpr inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hm.aemeasurable).mpr inferInstance
  have h : (μ.restrict s).map emit = (μ.restrict s).map moved := by
    apply Measure.map_congr
    apply ae_restrict_of_forall_mem hs
    intro x hx
    have hu := (unoccupied_iff x).mp hx
    simp [emit,moved,scatter,hu]
  refine le_antisymm ?_ ?_
  · have h₁ : (μ.restrict s).map emit ≤ μ.map emit := Measure.map_mono Measure.restrict_le_self he
    have h₂ : (μ.restrict s).map emit ≤ μ.map moved := h.trans_le
      (Measure.map_mono Measure.restrict_le_self hm)
    have hu := variation_le_of_common h₁ h₂
    rwa [map_measureReal_apply he MeasurableSet.univ,preimage_univ,
      measureReal_restrict_apply_univ] at hu
  · have hl := event_le (μ.map moved) (μ.map emit) hb
    have heq : (@emit k) ⁻¹' b = s := by
      ext x
      change emit x middleBand = 0 ↔ (pairCounts x).2 = 0
      rw [(band_values x).2.2.1,Nat.cast_eq_zero]
    have hmq : (@moved k) ⁻¹' b = univ := eq_univ_of_forall fun x => (band_values x).2.2.2.1
    rw [map_measureReal_apply he hb,map_measureReal_apply hm hb,heq,hmq,probReal_univ,
      variation,tvDist_comm] at hl
    exact hl

theorem empty_band (k : ℕ) (μ : Measure (ℕ × ℕ × ℕ)) [IsProbabilityMeasure μ] :
    (Measure.pi (fun _ : Fin k => μ)).real {x | (pairCounts x).2 = 0} =
      (μ.map (fun x => (offspring x).2)).real {0} ^ k := by
  let s := {x : ℕ × ℕ × ℕ | (offspring x).2 = 0}
  have he : {x : Fin k → ℕ × ℕ × ℕ | (pairCounts x).2 = 0} =
      Set.pi univ (fun _ => s) := by
    ext x
    simp [mem_pi,s,unoccupied_iff]
  rw [he,map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton _),
    measureReal_def,Measure.pi_pi,Finset.prod_const, Finset.card_univ,Fintype.card_fin,
    ENNReal.toReal_pow]
  rfl

theorem moved_target_distance {a c : ℝ} {k : ℕ} (ha : 0 < a) (hk : a+|c| ≤ k) :
    variation (gridTarget a c k) (movedTarget a c k) = 1 - Real.exp (-a) := by
  obtain ⟨hp,hs,ht,_⟩ := rates ha hk
  have he : singleRate a c k + sharedRate a c k = a/k := by
    rw [singleRate,sharedRate,← add_div,sub_add_cancel]
  rw [gridTarget,movedTarget,move_variation,empty_band,target,(triple_marginals hs ht).2,
    he,poissonMeasure_real_singleton,Real.coe_toNNReal _ (div_nonneg ha.le hp.le)]
  simp only [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one,← Real.exp_natCast_mul,
    mul_neg,mul_div_cancel₀ _ hp.ne']

theorem moved_source_distance {a c : ℝ} {k : ℕ} (π : Measure UnitAddCircle)
    [IsProbabilityMeasure π] (ha : 0 < a) (hk : a+|c| ≤ k) :
    variation (gridSource a c k π) (movedSource a c k π) = 1 - (1-a/k)^k := by
  obtain ⟨_,hs,ht,_,hq,hr⟩ := rates ha hk
  have he : singleRate a c k + sharedRate a c k = a/k := by
    rw [singleRate,sharedRate,← add_div,sub_add_cancel]
  have hf : ((source a c k).map (fun x => (offspring x).2)).real {0} = 1-a/k := by
    rw [source_four ha hk,map_measureReal_apply (measurable_of_countable _)
      (measurableSet_singleton _)]
    simp [four,offspring,measureReal_def, Measure.dirac_apply, ENNReal.toReal_add,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hq), ENNReal.toReal_ofReal hs]
    linarith
  have h := move_variation (Measure.pi (fun _ : Fin k => source a c k))
  rw [empty_band,hf,← observed_law a c k π,Measure.map_map (measurable_of_countable _)
    (measurable_observed a c k),Measure.map_map (measurable_of_countable _)
    (measurable_observed a c k)] at h
  exact h

end
end
end RareEventsOverview
