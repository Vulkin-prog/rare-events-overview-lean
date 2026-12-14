module

public import RareEventsOverview.Density
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A zero-density population that contributes half the limiting intensity

We use Mathlib's prime number theorem and keep the interval half-open.
-/

namespace RareEventsOverview
open MeasureTheory Set Real Filter Topology Asymptotics

noncomputable section
@[expose] public section

/-- Number of primes on the exact integer block [n,2n). -/
def primeBlock (n : ℕ) := ((Finset.Ico n (2*n)).filter Nat.Prime).card

theorem block_difference (n : ℕ) :
    (primeBlock n : ℝ) = (Nat.primeCounting' (2*n) : ℝ) - Nat.primeCounting' n := by
  have he : (Finset.Ico n (2*n)).filter Nat.Prime = (2*n).primesBelow \ n.primesBelow := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_Ico, Finset.mem_sdiff,Nat.mem_primesBelow]
    grind
  unfold primeBlock
  have h := Nat.primesBelow_mono (show n ≤ 2*n by omega)
  rw [he,Finset.card_sdiff_of_subset h,Nat.cast_sub (Finset.card_le_card h),
    Nat.primesBelow_card_eq_primeCounting',Nat.primesBelow_card_eq_primeCounting']

theorem strict_prime_count :
    Tendsto (fun n : ℕ => (Nat.primeCounting' n:ℝ) * (log n / n)) atTop (𝓝 1) := by
  have hp : Tendsto (fun n : ℕ => (Nat.primeCounting n:ℝ) * (log n / n)) atTop (𝓝 1) := by
    have hz : ∀ᶠ x : ℝ in atTop, x / log x ≠ 0 := by
      filter_upwards [eventually_gt_atTop 1] with x hx
      exact div_ne_zero (by linarith) (log_pos hx).ne'
    have h := (isEquivalent_iff_tendsto_one hz).mp Nat.isEquivalent_primeCounting
    apply (h.comp tendsto_natCast_atTop_atTop).congr'
    exact Eventually.of_forall fun n => by
      simp only [Function.comp_apply,Pi.div_apply,Nat.floor_natCast]
      rw [div_div_eq_mul_div, mul_div_assoc]
  have h0 : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have hlo := hp.sub h0
  rw [sub_zero] at hlo
  have hle : ∀ n : ℕ, (Nat.primeCounting n:ℝ) ≤ Nat.primeCounting' n + (1:ℝ) := by
    intro n
    have hu : Nat.primeCounting n ≤ Nat.primeCounting' n + 1 := by
      rw [Nat.primeCounting,Nat.primeCounting',Nat.count_succ]
      split <;> omega
    exact_mod_cast hu
  have hpos : ∀ᶠ n : ℕ in atTop, 0 ≤ log n / n := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    exact div_nonneg (log_pos (by exact_mod_cast hn)).le (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hp ?_ ?_
  · filter_upwards [hpos] with n hn
    have h := mul_le_mul_of_nonneg_right (hle n) hn
    linarith
  · filter_upwards [hpos] with n hn
    have hn' : Nat.primeCounting' n ≤ Nat.primeCounting n := Nat.monotone_primeCounting' (Nat.le_succ n)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn') hn

theorem dyadic_prime_count :
    Tendsto (fun n : ℕ => (primeBlock n:ℝ) * (log n / n)) atTop (𝓝 1) := by
  have h2 : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h2)
  have he := ((tendsto_const_nhds (x := (2:ℝ))).mul (strict_prime_count.comp h2)).mul
    ((tendsto_const_nhds (x := (1:ℝ))).sub ((tendsto_const_nhds (x := log 2)).div_atTop hl))
  have hd := he.sub strict_prime_count
  norm_num at hd
  refine hd.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  rw [block_difference]
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hln : 0 < log (2*n) := log_pos (by linarith)
  have hm : 0 < (n:ℝ) := by linarith
  field_simp
  rw [log_mul (by norm_num) hm.ne']
  ring

theorem vanishing_share :
    Tendsto (fun n : ℕ => (primeBlock n:ℝ)/n) atTop (𝓝 0) := by
  refine (dyadic_prime_count.div_atTop
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hl := log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
  simp only [Function.comp_apply]
  field_simp

/-- The arithmetic intensity calculation uses the actual primes in [N,2N). -/
theorem prime_intensities {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n : ℕ => (primeBlock n:ℝ)*primeMass (τ/n)) atTop (𝓝 τ) ∧
    Tendsto (fun n : ℕ => ((n:ℝ)-primeBlock n)*(τ/n)) atTop (𝓝 τ) ∧
    Tendsto (fun n : ℕ => (primeBlock n:ℝ)*primeMass (τ/n) +
      ((n:ℝ)-primeBlock n)*(τ/n)) atTop (𝓝 (2*τ)) := by
  have hp : Tendsto (fun n : ℕ => (primeBlock n:ℝ)*primeMass (τ/n)) atTop (𝓝 τ) := by
    have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have h := ((tendsto_const_nhds (x := τ)).mul dyadic_prime_count).mul
      ((tendsto_const_nhds (x := (1:ℝ))).add
        ((tendsto_const_nhds (x := 1-log τ)).div_atTop hl))
    rw [add_zero,mul_one,mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
    have h0 : 0 < (n:ℝ) := by linarith
    have hl' := log_pos hn'
    simp only [Function.comp_apply,primeMass,one_div,log_inv,log_div hτ.ne' h0.ne']
    field_simp
    ring
  have hc : Tendsto (fun n : ℕ => ((n:ℝ)-primeBlock n)*(τ/n)) atTop (𝓝 τ) := by
    have h := ((tendsto_const_nhds (x := (1:ℝ))).sub vanishing_share).mul
      (tendsto_const_nhds (x := τ))
    rw [sub_zero,one_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h0 : 0 < (n:ℝ) := by exact_mod_cast hn
    field_simp
  exact ⟨hp,hc,by rw [two_mul]; exact hp.add hc⟩

end
end
end RareEventsOverview
