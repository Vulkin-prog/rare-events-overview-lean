module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith

/-!
# Common mass and total variation

The probabilistic convention divides Mathlib's total variation norm by two.
A common submeasure passes to independent arrays, to an arbitrary independent
environment and to arbitrary measurable observations of the pair.
-/

namespace RareEventsOverview
open MeasureTheory Set
open scoped ENNReal

noncomputable section
@[expose] public section

variable {α β E : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace E]

/-- Total variation distance in the probability convention. -/
def variation (μ ν : Measure α) : ℝ := tvDist μ ν / 2

theorem variation_triangle (μ ν ξ : Measure α) [IsFiniteMeasure ν] :
    variation μ ξ ≤ variation μ ν + variation ν ξ := by
  unfold variation
  linarith [tvDist_triangle μ ν ξ]

theorem event_le (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set α} (hs : MeasurableSet s) :
    μ.real s - ν.real s ≤ variation μ ν := by
  have h := tvDist_triangle (μ.restrict s) (ν.restrict s) 0
  have hc := tvDist_triangle (ν.restrict sᶜ) (μ.restrict sᶜ) 0
  simp only [tvDist_zero_right, measureReal_restrict_apply_univ, probReal_compl_eq_one_sub hs] at h hc
  rw [tvDist_comm (ν.restrict sᶜ)] at hc
  unfold variation
  linarith [tvDist_restrict_add_compl (μ := μ) (ν := ν) hs]

theorem event_abs_le (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set α} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ variation μ ν := by
  have h := event_le ν μ hs
  rw [variation, tvDist_comm] at h
  exact abs_sub_le_iff.mpr ⟨event_le μ ν hs,h⟩

theorem variation_le_of_common {μ ν γ : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : γ ≤ μ) (hν : γ ≤ ν) :
    variation μ ν ≤ 1 - γ.real univ := by
  have := isFiniteMeasure_of_le μ hμ
  have h := tvDist_triangle μ γ ν
  rw [tvDist_of_ge hμ, tvDist_of_le hν, probReal_univ (μ := μ), probReal_univ (μ := ν)] at h
  unfold variation
  linarith

theorem map_common {μ ν γ : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : γ ≤ μ) (hν : γ ≤ ν) {f : α → β} (hf : Measurable f) :
    variation (μ.map f) (ν.map f) ≤ 1 - γ.real univ := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hf.aemeasurable).mpr inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := ν) hf.aemeasurable).mpr inferInstance
  simpa only [map_measureReal_apply hf MeasurableSet.univ, preimage_univ] using
    variation_le_of_common (Measure.map_mono hμ hf) (Measure.map_mono hν hf)

theorem power_mass (k : ℕ) (μ : Measure α) [IsFiniteMeasure μ] :
    (Measure.pi (fun _ : Fin k => μ)).real univ = μ.real univ ^ k := by
  simp [measureReal_def, Measure.pi_univ, ENNReal.toReal_pow]

theorem prod_mass (π : Measure E) [IsProbabilityMeasure π] (μ : Measure α)
    [IsFiniteMeasure μ] : (π.prod μ).real univ = μ.real univ := by
  simpa using measureReal_prod_prod (μ := π) (ν := μ) (univ : Set E) (univ : Set α)

variable [Countable α] [MeasurableSingletonClass α]

theorem le_of_singletons {μ ν : Measure α} (h : ∀ x, μ {x} ≤ ν {x}) :
    μ ≤ ν := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [← μ.tsum_indicator_apply_singleton s hs, ← ν.tsum_indicator_apply_singleton s hs]
  apply tsum_le_tsum
  intro x
  by_cases hx : x ∈ s
  · simpa only [indicator_of_mem hx] using h x
  · simp [hx]

theorem power_mono {μ ν : Measure α} [IsFiniteMeasure ν] (k : ℕ) (h : μ ≤ ν) :
    Measure.pi (fun _ : Fin k => μ) ≤ Measure.pi (fun _ : Fin k => ν) := by
  have := isFiniteMeasure_of_le ν h
  apply le_of_singletons
  intro x
  rw [Measure.pi_singleton, Measure.pi_singleton]
  exact Finset.prod_le_prod fun i _ => h {x i}

theorem power_common {μ ν γ : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (k : ℕ)
    (hμ : γ ≤ μ) (hν : γ ≤ ν) {f : (Fin k → α) → β} (hf : Measurable f) :
    variation ((Measure.pi (fun _ : Fin k => μ)).map f)
      ((Measure.pi (fun _ : Fin k => ν)).map f) ≤ 1 - γ.real univ ^ k := by
  have := isFiniteMeasure_of_le μ hμ
  rw [← power_mass k γ]
  exact map_common (power_mono k hμ) (power_mono k hν) hf

/-- Product bound with an arbitrary independent environment and a joint readout. -/
theorem joint_common {μ ν γ : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (π : Measure E)
    [IsProbabilityMeasure π] (k : ℕ) (hμ : γ ≤ μ) (hν : γ ≤ ν)
    {f : E × (Fin k → α) → β} (hf : Measurable f) :
    variation ((π.prod (Measure.pi (fun _ : Fin k => μ))).map f)
      ((π.prod (Measure.pi (fun _ : Fin k => ν))).map f) ≤ 1 - γ.real univ ^ k := by
  have := isFiniteMeasure_of_le μ hμ
  rw [← power_mass k γ, ← prod_mass π]
  exact map_common (Measure.prod_mono le_rfl (power_mono k hμ))
    (Measure.prod_mono le_rfl (power_mono k hν)) hf

end
end
end RareEventsOverview
