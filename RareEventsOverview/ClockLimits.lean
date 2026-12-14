module

public import RareEventsOverview.Shells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Limiting parameter checks for the record example

The arithmetic input on the hard scale is a hypothesis, supplied by the
cited Long runs paper. These results concern deterministic parameters.
-/

namespace RareEventsOverview
open Real Filter Topology
noncomputable section
@[expose] public section

theorem scale_relative :
    Tendsto (fun m => clockScale m / logSize m) atTop (𝓝 0) := by
  have hh := (log_power_small 1).sqrt
  rw [sqrt_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_large] with m hm
  have h : 0 < logSize m := by linarith [hm.1]
  have w : 0 < clockScale m := by linarith [hm.2.1]
  have h' := log_nonneg (by linarith [hm.1] : 1 ≤ logSize m)
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [pow_one,sq_sqrt (by positivity),div_pow,scale_square hm]
  field_simp

theorem log_scale_relative :
    Tendsto (fun m => log (logSize m) * clockScale m / logSize m) atTop (𝓝 0) := by
  have hh := (log_power_small 3).sqrt
  rw [sqrt_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_large] with m hm
  have h : 0 < logSize m := by linarith [hm.1]
  have w : 0 < clockScale m := by linarith [hm.2.1]
  have h' := log_nonneg (by linarith [hm.1] : 1 ≤ logSize m)
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [sq_sqrt (by positivity),div_pow,mul_pow,scale_square hm]
  field_simp

theorem cut_steps_relative :
    Tendsto (fun m => (cutSteps m:ℝ) / logSize m) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds scale_relative ?_ ?_
  · filter_upwards [eventually_large] with m hm
    exact div_nonneg (Nat.cast_nonneg _) (by linarith [hm.1])
  filter_upwards [eventually_large] with m hm
  have hp : 0 < 4 * log 2 := by linarith [beta_bounds.1]
  have w : 0 ≤ clockScale m := by linarith [hm.2.1]
  apply div_le_div_of_nonneg_right _ (by linarith [hm.1])
  exact (Nat.floor_le (div_nonneg w hp.le)).trans
    (div_le_self w (by linarith [beta_bounds.1]))

theorem duration_grows : Tendsto duration atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (clock_grows.atTop_div_const (by norm_num : (0:ℝ) < 8))
  filter_upwards [eventually_large] with m hm
  obtain ⟨hl,_,h,_⟩ := duration_bounds hm
  exact h.trans (mul_le_of_le_one_right (by linarith) beta_bounds.2.le)

theorem duration_equivalent :
    Tendsto (fun m => duration m / (clockScale m / (8*log 2))) atTop (𝓝 1) := by
  have hu : Tendsto (fun m => 1 + 8/clockScale m) atTop (𝓝 1) := by
    simpa using (clock_grows.const_div_atTop 8).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_large] with m hm
    have hp : 0 < log 2 := by linarith [beta_bounds.1]
    have w : 0 < clockScale m := by linarith [hm.2.1]
    field_simp
    linarith [(duration_bounds hm).2.2.1]
  filter_upwards [eventually_large] with m hm
  have hp : 0 < log 2 := by linarith [beta_bounds.1]
  have w : 0 < clockScale m := by linarith [hm.2.1]
  field_simp
  linarith [(duration_bounds hm).2.2.2]

theorem intensity_grows : Tendsto intensity atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (clock_grows.atTop_div_const (by norm_num : (0:ℝ) < 8))
  filter_upwards [eventually_large] with m hm
  obtain ⟨hp,h⟩ := intensity_log hm
  linarith [(abs_le.mp h).1,hm.2.1,log_le_sub_one_of_pos hp]

theorem initial_intensity_log {m : ℕ} (hm : large m) :
    0 < intensity m * 2^(-duration m) ∧
    |log (intensity m * 2^(-duration m))-clockScale m/8| ≤ 3 := by
  obtain ⟨hp,h⟩ := intensity_log hm
  obtain ⟨_,_,hl,hu⟩ := duration_bounds hm
  rw [log_mul hp.ne' (by positivity),log_rpow (by norm_num : (0:ℝ)<2)]
  exact ⟨by positivity,abs_le.mpr ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩⟩

theorem initial_intensity_grows :
    Tendsto (fun m => intensity m * 2^(-duration m)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (clock_grows.atTop_div_const (by norm_num : (0:ℝ) < 16))
  filter_upwards [eventually_large] with m hm
  obtain ⟨hp,h⟩ := initial_intensity_log hm
  linarith [(abs_le.mp h).1,hm.2.1,log_le_sub_one_of_pos hp]

theorem mesh_product_small :
    Tendsto (fun m => duration m * mesh m) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (log_size_grows.const_div_atTop 1) ?_ ?_
  · filter_upwards [eventually_large] with m hm
    exact mul_nonneg (by linarith [(duration_bounds hm).1]) (mesh_bounds hm).2.1.le
  filter_upwards [eventually_large] with m hm
  exact (mesh_bounds hm).2.2.2.1

theorem initial_mesh_grows :
    Tendsto (fun m => (initial m:ℝ) * mesh m) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (log_size_grows.atTop_div_const (by norm_num : (0:ℝ) < 5))
  filter_upwards [eventually_large] with m hm
  exact (mesh_bounds hm).2.2.2.2.1

theorem initial_fraction_small :
    Tendsto (fun m => (initial m:ℝ) / horizon m) atTop (𝓝 0) := by
  have he : Tendsto (fun m => exp (-clockScale m/8)) atTop (𝓝 0) := by
    simpa [Function.comp_def,neg_div] using
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (clock_grows.atTop_div_const (by norm_num : (0:ℝ)<8)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · exact Eventually.of_forall fun m => by positivity
  filter_upwards [eventually_large] with m hm
  rw [div_le_iff₀ (horizon_bounds hm).2.2,mul_comm]
  exact (initial_floor hm).2.2.2.2

theorem last_physical_fraction :
    Tendsto (fun m => ((horizon m:ℝ)/2) / ((horizon m:ℝ)-initial m)) atTop (𝓝 (1/2)) := by
  have hh := (tendsto_const_nhds (x:=(1:ℝ)/2)).div
    ((tendsto_const_nhds (x:=(1:ℝ))).sub initial_fraction_small) (by norm_num)
  rw [sub_zero,div_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_large] with m hm
  have hn := (horizon_bounds hm).2.2
  have hi : (initial m:ℝ) < horizon m := by exact_mod_cast (initial_floor hm).2.2.1
  have h₀ : 0 < (horizon m:ℝ)-initial m := by linarith
  simp only [Pi.div_apply]
  rw [show 1-(initial m:ℝ)/horizon m = ((horizon m:ℝ)-initial m)/horizon m by rw [sub_div,div_self hn.ne']]
  field_simp

end
end
end RareEventsOverview
