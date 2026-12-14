module

public import RareEventsOverview.Voids
public import RareEventsOverview.PrimeIntensity
import Mathlib.Tactic.Linarith

/-!
# Continuity of the Poisson comparison in the intensity

The last result separates the only stochastic input in the example of
Section 3.4 from the deterministic computation of the two limiting means.
-/

namespace RareEventsOverview
open MeasureTheory ProbabilityTheory Set Real Topology Filter
open scoped ENNReal
noncomputable section
@[expose] public section

theorem poisson_increment {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    variation (poissonMeasure s.toNNReal) (poissonMeasure (s+t).toNNReal) ≤ t := by
  let μ := poissonMeasure s.toNNReal
  have he : ENNReal.ofReal (exp (-t)) ≤ 1 :=
    ENNReal.ofReal_le_one.mpr (exp_le_one_iff.mpr (by linarith))
  have hl : ENNReal.ofReal (exp (-t)) • μ ≤ μ := by
    intro b
    rw [smul_apply,smul_eq_mul]
    exact mul_le_of_le_one_left (by simp) he
  refine (variation_le_of_common hl (poisson_lower hs ht)).trans ?_
  rw [measureReal_def,smul_apply,smul_eq_mul,measure_univ,mul_one,
    ENNReal.toReal_ofReal (exp_pos _).le]
  linarith [add_one_le_exp (-t)]

theorem poisson_stability {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    variation (poissonMeasure s.toNNReal) (poissonMeasure t.toNNReal) ≤ |s-t| := by
  rcases le_total s t with h|h
  · have hu := poisson_increment hs (sub_nonneg.mpr h)
    rw [add_sub_cancel] at hu
    rwa [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  rw [variation,tvDist_comm,← variation,abs_of_nonneg (sub_nonneg.mpr h)]
  simpa only [add_sub_cancel] using poisson_increment ht (sub_nonneg.mpr h)

theorem poisson_transfer {μ : ℕ → Measure ℕ} {u : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hu : Tendsto u atTop (𝓝 a))
    (h : Tendsto (fun n => variation (μ n) (poissonMeasure (u n).toNNReal)) atTop (𝓝 0)) :
    Tendsto (fun n => variation (μ n) (poissonMeasure a.toNNReal)) atTop (𝓝 0) := by
  have h₀ := h.add (hu.sub_const a).abs
  rw [sub_self,abs_zero,add_zero] at h₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₀
    (Eventually.of_forall fun _ => variation_nonneg _ _) ?_
  filter_upwards [hu.eventually_const_le ha] with n hn
  exact (variation_triangle _ (poissonMeasure (u n).toNNReal) _).trans
    (add_le_add le_rfl (poisson_stability hn ha.le))

/-- The arithmetic comparison with the moving intensity is cited separately.
The dyadic prime number theorem and the transfer to 2τ are proved here. -/
theorem dyadic_limit {τ : ℝ} (hτ : 0 < τ) (μ : ℕ → Measure ℕ)
    (h : Tendsto (fun n => variation (μ n)
      (poissonMeasure ((primeBlock n:ℝ)*primeMass (τ/n) +
        ((n:ℝ)-primeBlock n)*(τ/n)).toNNReal)) atTop (𝓝 0)) :
    Tendsto (fun n => variation (μ n) (poissonMeasure (2*τ).toNNReal)) atTop (𝓝 0) :=
  poisson_transfer (by positivity) (prime_intensities hτ).2.2 h

end
end
end RareEventsOverview
