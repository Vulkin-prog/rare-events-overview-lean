module

public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Algebra.Field.ZMod

/-!
# Exact conditioning with private coordinates

The uniform coordinate can take values in any finite additive group.
The remaining input is allowed to have any probability law on a countable space.
-/

namespace RareEventsOverview
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section
public section

variable {V G : Type} [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V]
  [AddGroup G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

theorem graph_restriction (μ : Measure V) (a : V → G) (w : G) :
    (μ.prod (uniformOn (univ : Set G))).restrict {x | x.2 + a x.1 = w} =
      (Fintype.card G : ℝ≥0∞)⁻¹ • μ.map (fun v => (v,w-a v)) := by
  apply Measure.ext_of_singleton
  rintro ⟨v,u⟩
  rw [Measure.restrict_apply (measurableSet_singleton _),smul_apply,smul_eq_mul,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  by_cases h : u + a v = w
  · have hh : u = w-a v := eq_sub_iff_add_eq.mpr h
    have hu : (fun v => (v,w-a v)) ⁻¹' {(v,u)} = {v} := by
      ext x
      simp only [mem_preimage,mem_singleton_iff,Prod.mk.injEq]
      exact ⟨And.left,fun e => ⟨e,by rw [e,hh]⟩⟩
    rw [hu,singleton_inter_of_mem (by exact h),← singleton_prod_singleton,
      Measure.prod_prod,uniformOn_univ, Measure.count_singleton,one_div,mul_comm]
  · have hu : (fun v => (v,w-a v)) ⁻¹' {(v,u)} = ∅ := by
      ext x
      simp only [mem_preimage,mem_singleton_iff,Prod.mk.injEq,mem_empty_iff_false,iff_false]
      rintro ⟨rfl,he⟩
      exact h (eq_sub_iff_add_eq.mp he.symm)
    rw [hu,singleton_inter_of_notMem (by exact h),measure_empty,measure_empty,mul_zero]

/-- Force the output while keeping the entire environment. The full pair
has the conditional law, even when some environments have zero mass. -/
theorem private_forcing (μ : Measure V) [IsProbabilityMeasure μ] (a : V → G) (w : G) :
    (μ.prod (uniformOn (univ : Set G))) {x | x.2 + a x.1 = w} = (Fintype.card G : ℝ≥0∞)⁻¹ ∧
    ProbabilityTheory.cond (μ.prod (uniformOn (univ : Set G))) {x | x.2 + a x.1 = w} =
      μ.map (fun v => (v,w-a v)) := by
  have he := graph_restriction μ a w
  have hp := congrArg (fun m : Measure (V × G) => m univ) he
  simp only [Measure.restrict_apply_univ,smul_apply,smul_eq_mul,
    Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
    preimage_univ,measure_univ,mul_one] at hp
  refine ⟨hp,?_⟩
  rw [ProbabilityTheory.cond,he,hp,inv_inv,smul_smul,
    ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _),one_smul]

theorem binary_uniform_mass (r : ℕ)
    (u : Fin r → ZMod 2) :
    uniformOn univ {u} = ((2:ℝ≥0∞)^r)⁻¹ := by
  simp [uniformOn_univ,ZMod.card]

end
end
end RareEventsOverview
