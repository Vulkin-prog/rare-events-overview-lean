module

public import RareEventsOverview.Variation
public import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Tactic.Linarith

/-!
# The supremum over events and the two forms of contraction
-/

namespace RareEventsOverview
open MeasureTheory Set

noncomputable section
public section

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
  (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem optimal_common :
    ∃ γ : Measure α, γ ≤ μ ∧ γ ≤ ν ∧ 1 - γ.real univ = variation μ ν := by
  obtain ⟨s,hs⟩ := exists_isHahnDecomposition μ ν
  refine ⟨μ.restrict s + ν.restrict sᶜ,?_,?_,?_⟩
  · exact (add_le_add le_rfl hs.ge_on_compl).trans_eq
      (Measure.restrict_add_restrict_compl hs.measurableSet)
  · exact (add_le_add hs.le_on le_rfl).trans_eq
      (Measure.restrict_add_restrict_compl hs.measurableSet)
  · rw [measureReal_add_apply,measureReal_restrict_apply_univ,measureReal_restrict_apply_univ,
      variation,hs.tvDist_eq,probReal_compl_eq_one_sub hs.measurableSet,
      probReal_compl_eq_one_sub hs.measurableSet]
    ring

/-- The probability convention agrees exactly with the event definition in Section 1. -/
theorem variation_greatest :
    IsGreatest {r : ℝ | ∃ s : Set α, MeasurableSet s ∧ r = |μ.real s - ν.real s|}
      (variation μ ν) := by
  obtain ⟨s,hs⟩ := exists_isHahnDecomposition μ ν
  constructor
  · refine ⟨s,hs.measurableSet,le_antisymm ?_ (event_abs_le _ _ hs.measurableSet)⟩
    rw [variation,hs.tvDist_eq,probReal_compl_eq_one_sub hs.measurableSet,
      probReal_compl_eq_one_sub hs.measurableSet]
    linarith [neg_le_abs (μ.real s - ν.real s)]
  · rintro _ ⟨s,hs,rfl⟩
    exact event_abs_le μ ν hs

/-- Applying the same measurable observation to both laws can only decrease the error. -/
theorem observation_contraction {f : α → β} (hf : Measurable f) :
    variation (μ.map f) (ν.map f) ≤ variation μ ν := by
  obtain ⟨γ,h₁,h₂,h⟩ := optimal_common μ ν
  exact (map_common h₁ h₂ hf).trans_eq h

/-- The observation may itself be random, provided the same conditional law is used. -/
theorem kernel_contraction {f : α → Measure β} (hf : Measurable f)
    [∀ x, IsProbabilityMeasure (f x)] :
    variation (μ.bind f) (ν.bind f) ≤ variation μ ν := by
  have mass : ∀ ρ : Measure α, (ρ.bind f) univ = ρ univ := by
    intro ρ
    simp [Measure.bind_apply MeasurableSet.univ hf.aemeasurable]
  have mono : ∀ {ρ ξ : Measure α}, ρ ≤ ξ → ρ.bind f ≤ ξ.bind f := by
    intro ρ ξ h
    refine Measure.le_iff.mpr fun s hs => ?_
    rw [Measure.bind_apply hs hf.aemeasurable, Measure.bind_apply hs hf.aemeasurable]
    exact lintegral_mono' h le_rfl
  have : IsProbabilityMeasure (μ.bind f) := ⟨(mass μ).trans measure_univ⟩
  have : IsProbabilityMeasure (ν.bind f) := ⟨(mass ν).trans measure_univ⟩
  obtain ⟨γ,h₁,h₂,h⟩ := optimal_common μ ν
  have hu := variation_le_of_common (mono h₁) (mono h₂)
  rwa [measureReal_def,mass,← measureReal_def,h] at hu

end
end
end RareEventsOverview
