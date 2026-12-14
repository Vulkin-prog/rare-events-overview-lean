module

public import RareEventsOverview.Clocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Explicit bounds for all floor and ceiling operations in the shell example
-/

namespace RareEventsOverview
open MeasureTheory Real Set Filter Topology
noncomputable section
public section

theorem horizon_bounds {m : ℕ} (hm : large m) :
    (m:ℝ)/2 ≤ horizon m ∧ (horizon m:ℝ) ≤ m ∧ 0 < (horizon m:ℝ) := by
  obtain ⟨hp,_,hh⟩ := size_lower hm
  have hc : cutLength m ≤ m := by
    exact_mod_cast (show (cutLength m:ℝ) ≤ m by linarith [(cut_bounds hm).2.1])
  rw [horizon,Nat.cast_sub hc]
  have h := (cut_bounds hm).2.1
  exact ⟨by linarith, by linarith [Nat.cast_nonneg (α:=ℝ) (cutLength m)], by linarith⟩

theorem intensity_log {m : ℕ} (hm : large m) :
    0 < intensity m ∧ |log (intensity m)-clockScale m/4| ≤ 2 := by
  obtain ⟨hl,hu,hp⟩ := horizon_bounds hm
  have h₀ := (size_lower hm).1
  have h := abs_le.mp (cut_bounds hm).2.2
  have hi := log_le_log (div_pos h₀ (by norm_num)) hl
  have hj := log_le_log hp hu
  rw [log_div h₀.ne' (by norm_num)] at hi
  change logSize m - log 2 ≤ _ at hi
  change _ ≤ logSize m at hj
  unfold intensity
  rw [log_div hp.ne' (by positivity),log_pow]
  exact ⟨by positivity,abs_le.mpr ⟨by linarith [beta_bounds.2],by linarith⟩⟩

theorem initial_floor {m : ℕ} (hm : large m) :
    let y := (horizon m:ℝ) * exp (-clockScale m/8)
    logSize m ^ 5 ≤ initial m ∧ 0 < (initial m:ℝ) ∧ initial m < horizon m ∧
      y/2 ≤ initial m ∧ (initial m:ℝ) ≤ y := by
  obtain ⟨hl,_,hp⟩ := horizon_bounds hm
  obtain ⟨h0,hpow,_⟩ := size_lower hm
  let y := (horizon m:ℝ) * exp (-clockScale m/8)
  have he : exp (logSize m / 2) / 2 ≤ y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (exp_pos (-clockScale m/8)).le)
    have h := exp_le_exp.mpr (show logSize m / 2 ≤ logSize m + (-clockScale m/8)
      by linarith [scale_le hm,hm.1])
    rw [exp_add,show exp (logSize m) = m from exp_log h0] at h
    linarith
  have h10 := hm.1
  have h5 : 1 ≤ logSize m ^ 5 := one_le_pow₀ (by linarith)
  have h6 : logSize m ^ 5 * 10 ≤ logSize m ^ 6 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left h10 (by linarith)
  have hfl : (initial m:ℝ) ≤ y := Nat.floor_le (by positivity)
  have hfr : y < (initial m:ℝ)+1 := Nat.lt_floor_add_one _
  have hlow : logSize m ^ 5 ≤ initial m := by linarith
  have hy : y < horizon m :=
    mul_lt_of_lt_one_right hp (exp_lt_one_iff.mpr (by linarith [hm.2.1]))
  exact ⟨hlow,by linarith,by exact_mod_cast hfl.trans_lt hy, by linarith,hfl⟩

theorem duration_bounds {m : ℕ} (hm : large m) :
    1 ≤ duration m ∧ duration m ≤ clockScale m ∧
    clockScale m/8 ≤ duration m * log 2 ∧ duration m * log 2 ≤ clockScale m/8 + 1 := by
  obtain ⟨_,hi,_,hlo,hup⟩ := initial_floor hm
  have hn := (horizon_bounds hm).2.2
  have hmul := mul_pos hn (exp_pos (-clockScale m/8))
  have hl := log_le_log (div_pos hmul (by norm_num)) hlo
  have hu := log_le_log hi hup
  rw [log_div hmul.ne' (by norm_num), log_mul hn.ne' (exp_pos _).ne',log_exp] at hl
  rw [log_mul hn.ne' (exp_pos _).ne',log_exp] at hu
  obtain ⟨hb,hb'⟩ := beta_bounds
  have hbp : 0 < log 2 := by linarith
  have ht : duration m * log 2 = log (horizon m:ℝ) - log (initial m:ℝ) := by
    rw [duration,div_mul_cancel₀ _ hbp.ne',log_div hn.ne' hi.ne']
  have hw := hm.2.1
  have hd : 1 ≤ duration m := by nlinarith
  exact ⟨hd,by nlinarith,by linarith,by linarith⟩

theorem mesh_raw {H T : ℝ} (h : 10 ≤ H) (ht : 1 ≤ T) (hu : T ≤ H) :
    let J := ⌈T * (1+T)^2 * H⌉₊
    let d := T / (J:ℝ)
    1 ≤ J ∧ 0 < d ∧ d ≤ 1 ∧ T*d ≤ 1/H ∧ d⁻¹ ≤ 5*H^4 := by
  let J := ⌈T * (1+T)^2 * H⌉₊
  have hH : 0 < H := by linarith
  have hT : 0 < T := by linarith
  have hJ : 0 < J := Nat.ceil_pos.mpr (by positivity)
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have hlo : T*(1+T)^2*H ≤ J := Nat.le_ceil _
  have hup : (J:ℝ) < T*(1+T)^2*H+1 := Nat.ceil_lt_add_one (by positivity)
  have h1 : T ≤ (1+T)^2 := by nlinarith
  have h2 : T*T*H ≤ J := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h1 hT.le) hH.le).trans hlo
  have hd : T*(T/J) ≤ 1/H := by
    rw [← mul_div_assoc,div_le_div_iff₀ hJ' hH,one_mul]
    exact h2
  have hk : T*(1+T)^2*H ≤ H*(2*H)^2*H := by
    gcongr
    linarith
  have he : (J:ℝ) ≤ 5*H^4 := by
    have hh : 1 ≤ H^4 := one_le_pow₀ (by linarith)
    linarith
  refine ⟨hJ,div_pos hT hJ',?_,hd,?_⟩
  · have hh := le_mul_of_one_le_left (div_pos hT hJ').le ht
    exact hh.trans (hd.trans (one_div_le_one_div_of_le (by norm_num) (by linarith : 1 ≤ H)
      |>.trans_eq (by norm_num)))
  · rw [inv_div]
    exact (div_le_self hJ'.le ht).trans he

theorem mesh_bounds {m : ℕ} (hm : large m) :
    1 ≤ shells m ∧ 0 < mesh m ∧ mesh m ≤ 1 ∧ duration m * mesh m ≤ 1/logSize m ∧
    logSize m / 5 ≤ (initial m:ℝ)*mesh m ∧
    0 ≤ log (2 + duration m + (mesh m)⁻¹) ∧
    log (2 + duration m + (mesh m)⁻¹) ≤ 5 * log (logSize m) := by
  have h := hm.1
  have hH : 0 < logSize m := by linarith
  obtain ⟨ht,hu,_⟩ := duration_bounds hm
  have hv : duration m ≤ logSize m := by linarith [scale_le hm]
  obtain ⟨hj,hd,hd',hd₁,hd₂⟩ := mesh_raw h ht hv
  change 0 < mesh m at hd
  change (mesh m)⁻¹ ≤ 5 * logSize m ^ 4 at hd₂
  have hp := (initial_floor hm).1
  have hlog : 1 ≤ 2 + duration m + (mesh m)⁻¹ := by linarith [inv_pos.mpr hd]
  refine ⟨hj,hd,hd',hd₁,?_,log_nonneg hlog,?_⟩
  · rw [← div_le_iff₀ hd]
    rw [div_eq_mul_inv]
    refine le_trans (mul_le_mul_of_nonneg_left hd₂ (by positivity : 0 ≤ logSize m / 5)) ?_
    exact le_trans (le_of_eq (by ring : logSize m / 5 * (5 * logSize m ^ 4) =
      logSize m ^ 5)) hp
  · have h4 : logSize m ≤ logSize m ^ 4 := by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ logSize m) (by decide : 1 ≤ 4)
    have h5 : 10 * logSize m ^ 4 ≤ logSize m ^ 5 := by
      rw [pow_succ, mul_comm 10]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    have hh : 2 + duration m + (mesh m)⁻¹ ≤ logSize m ^ 5 := by linarith
    have hh' := log_le_log (by linarith) hh
    rw [log_pow] at hh'
    norm_num at hh'
    exact hh'

end
end
end RareEventsOverview
