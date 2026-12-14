module

public import RareEventsOverview.Laws
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Void events, convergence, and the incorrect comparison law
-/

namespace RareEventsOverview
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section
public section

theorem point_void_event : points ⁻¹' {0} = {(0,0,0)} := by
  ext ⟨i,j,l⟩
  simp [points,offspring]
  aesop

theorem total_zero {k : ℕ} (x : Fin k → ℕ × ℕ × ℕ) :
    points (aggregate x) = 0 ↔ x = (fun _ => (0,0,0)) := by
  have he : points (aggregate x) = ∑ i, points (x i) := by
    simp [points,aggregate,offspring,Finset.sum_add_distrib]
  rw [he,Finset.sum_eq_zero_iff_of_nonneg (by intros;omega)]
  simp only [Finset.mem_univ,forall_const,funext_iff]
  apply forall_congr'
  intro i
  exact Set.ext_iff.mp point_void_event (x i)

theorem point_source_eq (a c : ℝ) (k : ℕ) (π : Measure UnitAddCircle) [IsProbabilityMeasure π] :
    pointSource a c k π =
      (Measure.pi (fun _ : Fin k => source a c k)).map (fun x => points (aggregate x)) := by
  rw [← observed_law a c k π, Measure.map_map (measurable_of_countable _)
    (measurable_observed a c k)]
  rfl

instance pointSourceProbability (a c : ℝ) (k : ℕ) (π : Measure UnitAddCircle)
    [IsProbabilityMeasure π] : IsProbabilityMeasure (pointSource a c k π) := by
  rw [point_source_eq]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    inferInstance

theorem source_void {a c : ℝ} {k : ℕ} (π : Measure UnitAddCircle)
    [IsProbabilityMeasure π] (ha : 0 < a) (hk : a+|c| ≤ k) :
    (pointSource a c k π).real {0} = (1 - active a c k)^k := by
  have he : (fun x : Fin k → ℕ × ℕ × ℕ => points (aggregate x)) ⁻¹' {0} =
      {fun _ => (0,0,0)} := Set.ext fun x => total_zero x
  rw [point_source_eq, map_measureReal_apply (measurable_of_countable _)
    (measurableSet_singleton _),he,measureReal_def,Measure.pi_singleton,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow]
  exact congrArg (fun z : ℝ => z ^ k) (source_table ha hk).1

theorem target_void {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    (pointLimit a c).real {0} = Real.exp (-(2*a-overlap a c)) := by
  obtain ⟨hb,hle,_⟩ := overlap_bounds ha c
  rw [pointLimit,map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton _),
    point_void_event,combined,(triple_table (sub_nonneg.mpr hle) hb).1]
  congr 1
  ring

theorem gap_at_limit {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    Real.exp (-2*a) * (Real.exp (overlap a c)-1) ≤
      variation (pointLimit a c) (poissonMeasure (2*a).toNNReal) := by
  have h := event_le (pointLimit a c) (poissonMeasure (2*a).toNNReal)
    (measurableSet_singleton 0)
  rw [target_void ha,poissonMeasure_real_singleton,Real.coe_toNNReal _ (by positivity),
    show -(2*a-overlap a c) = -2*a + overlap a c by ring,Real.exp_add] at h
  norm_num at h
  rw [neg_mul]
  linarith

theorem gap_positive {a c : ℝ} (hb : 0 < overlap a c) :
    0 < Real.exp (-2*a) * (Real.exp (overlap a c)-1) :=
  mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hb))

theorem variation_nonneg {α : Type} [MeasurableSpace α] (μ ν : Measure α) :
    0 ≤ variation μ ν := div_nonneg tvDist_nonneg (by norm_num)

theorem error_tendsto {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Tendsto (errorBound a c) atTop (𝓝 0) := by
  have hp := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (a+|c|)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds (x := (2*a-overlap a c)^2) |>.div_atTop tendsto_natCast_atTop_atTop)
    ?_ ?_
  · filter_upwards [hp] with k hk
    exact (variation_nonneg _ _).trans (grid_comparison (volume : Measure UnitAddCircle) ha hk).1
  · filter_upwards [hp] with k hk
    exact (error_le ha hk).1.trans (error_le ha hk).2

theorem count_convergence {a : ℝ} (ha : 0 < a) (c : ℝ)
    (π : Measure UnitAddCircle) [IsProbabilityMeasure π] :
    Tendsto (fun k => variation (pairSource a c k π) (pairLimit a c)) atTop (𝓝 0) ∧
    Tendsto (fun k => variation (pointSource a c k π) (pointLimit a c)) atTop (𝓝 0) := by
  have hp := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (a+|c|)
  constructor
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (error_tendsto ha c)
      (Eventually.of_forall fun _ => variation_nonneg _ _)
      (hp.mono fun _ hk => (counts_comparison π ha hk).1)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (error_tendsto ha c)
      (Eventually.of_forall fun _ => variation_nonneg _ _)
      (hp.mono fun _ hk => (counts_comparison π ha hk).2)

/-- In fact the distance to every fixed reference law converges. -/
theorem reference_convergence {a : ℝ} (ha : 0 < a) (c : ℝ)
    (π : Measure UnitAddCircle) [IsProbabilityMeasure π] (ν : Measure ℕ) :
    Tendsto (fun k => variation (pointSource a c k π) ν) atTop
      (𝓝 (variation (pointLimit a c) ν)) := by
  have he := (count_convergence ha c π).2
  have lo := (tendsto_const_nhds (x := variation (pointLimit a c) ν)).sub he
  have hi := he.add (tendsto_const_nhds (x := variation (pointLimit a c) ν))
  rw [sub_zero] at lo
  rw [zero_add] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi ?_ ?_
  · intro k
    have h := variation_triangle (pointLimit a c) (pointSource a c k π) ν
    change variation (pointLimit a c) ν - variation (pointSource a c k π) (pointLimit a c) ≤ _
    have hs : variation (pointLimit a c) (pointSource a c k π) =
        variation (pointSource a c k π) (pointLimit a c) := by rw [variation,variation,tvDist_comm]
    rw [hs] at h
    linarith
  · exact fun k => variation_triangle (pointSource a c k π) (pointLimit a c) ν

/-- The void lower bound survives the limit independently of moment calculations. -/
theorem wrong_reference {a : ℝ} (ha : 0 < a) (c : ℝ)
    (π : Measure UnitAddCircle) [IsProbabilityMeasure π] :
    Real.exp (-2*a)*(Real.exp (overlap a c)-1) ≤
      liminf (fun k => variation (pointSource a c k π) (poissonMeasure (2*a).toNNReal)) atTop := by
  rw [(reference_convergence ha c π _).liminf_eq]
  exact gap_at_limit ha.le c

end
end
end RareEventsOverview
