module

public import RareEventsOverview.ClockLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Unconditional budget from the hard scale asymptotic

The two estimates needed here already hold under much weaker bounds
than the asymptotic in Long runs, Proposition 4.2.
-/

namespace RareEventsOverview
open Real Filter Topology
noncomputable section
@[expose] public section

/-- Two-sided comparison at the square-root scale. -/
def scaleComparison (v : ℕ → ℝ) : Prop :=
  ∀ᶠ m in atTop, clockScale m / 2 ≤ v m ∧ v m ≤ clockScale m

theorem hard_scale_comparison {v : ℕ → ℝ}
    (hv : Tendsto (fun m => v m / clockScale m) atTop (𝓝 (1/√2))) :
    scaleComparison v := by
  have hp : (0:ℝ) < √2 := by positivity
  have he := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hl : (1:ℝ)/2 < 1 / √2 := by
    rw [lt_div_iff₀ hp]
    nlinarith
  have hu : (1:ℝ)/√2 < 1 := by
    rw [div_lt_iff₀ hp]
    nlinarith
  filter_upwards [eventually_large,hv.eventually_const_le hl,hv.eventually_le_const hu]
    with m hm h₁ h₂
  have hw : 0 < clockScale m := by linarith [hm.2.1]
  rw [le_div_iff₀ hw] at h₁
  rw [div_le_iff₀ hw] at h₂
  exact ⟨by linarith, by linarith⟩

theorem unconditional_budget {v : ℕ → ℝ} (hv : scaleComparison v) (c : ℝ) :
    ∀ᶠ m in atTop, 1 ≤ intensity m ∧ duration m ≤ 2 * v m ∧
      log (intensity m) ≤ v m - c * (logSize m / v m) := by
  filter_upwards [eventually_large,hv,
    (tendsto_log_atTop.comp log_size_grows).eventually_ge_atTop (16*c)]
    with m hm hv₁ hc
  change 16*c ≤ log (logSize m) at hc
  have hw := hm.2.1
  have hh : 0 < logSize m := by linarith [hm.1]
  have h₀ : 0 < v m := by linarith [hv₁.1]
  obtain ⟨hp,hq⟩ := intensity_log hm
  obtain ⟨hl,hu⟩ := abs_le.mp hq
  have h : c * (logSize m / v m) ≤ clockScale m / 8 := by
    rw [← mul_div_assoc,div_le_iff₀ h₀]
    nlinarith [mul_le_mul_of_nonneg_left hc hh.le,scale_square hm,
      mul_le_mul_of_nonneg_left hv₁.1 (by linarith : 0 ≤ clockScale m)]
  exact ⟨(log_nonneg_iff hp).mp (by linarith),
    by linarith [(duration_bounds hm).2.1,hv₁.1], by linarith [hv₁.1]⟩

theorem shell_log_small {v : ℕ → ℝ} (hv : scaleComparison v) :
    Tendsto (fun m => log (2 + duration m + (mesh m)⁻¹) / (logSize m / v m))
      atTop (𝓝 0) := by
  have hh : Tendsto (fun m => 5 * (log (logSize m) * clockScale m / logSize m))
      atTop (𝓝 0) := by simpa using log_scale_relative.const_mul 5
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [eventually_large,hv] with m hm hc
    exact div_nonneg (mesh_bounds hm).2.2.2.2.2.1
      (div_nonneg (by linarith [hm.1]) (by linarith [hm.2.1,hc.1]))
  filter_upwards [eventually_large,hv] with m hm hc
  have hh₀ : 0 < logSize m := by linarith [hm.1]
  have hv₀ : 0 < v m := by linarith [hc.1,hm.2.1]
  have h := mul_le_mul (mesh_bounds hm).2.2.2.2.2.2 hc.2 hv₀.le
    (mul_nonneg (by norm_num) (log_nonneg (by linarith [hm.1])))
  rw [div_div_eq_mul_div,← mul_div_assoc,← mul_assoc]
  exact div_le_div_of_nonneg_right h hh₀.le

end
end
end RareEventsOverview
