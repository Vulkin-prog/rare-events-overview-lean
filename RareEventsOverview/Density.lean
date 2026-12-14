module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The logarithmic prime density

Symmetry first reduces each centred integral to twice the positive half.
After scaling by two the second moment follows from an explicit primitive.
-/

namespace RareEventsOverview
open MeasureTheory Set Real

noncomputable section
@[expose] public section

/-- Prime mass of a centred arc of length u for the logarithmic density. -/
def primeMass (u : ℝ) : ℝ := u * (1 + log (1/u))

/-- The antiderivative with the continuous value zero at the left endpoint. -/
def logPrimitive (x : ℝ) := x * (log x)^2 - 2*(x*log x) + 2*x

theorem primitive_continuous : ContinuousOn logPrimitive (Icc 0 1) := by
  let f : ℝ → ℝ := fun x => 4*(√x * log (√x))^2 - 2*(x*log x) + 2*x
  have hf : Continuous f :=
    ((continuous_const.mul ((continuous_mul_log.comp continuous_sqrt).pow 2)).sub
      (continuous_const.mul continuous_mul_log)).add (continuous_const.mul continuous_id)
  apply hf.continuousOn.congr
  intro x hx
  simp only [f,logPrimitive,log_sqrt hx.1,mul_pow,Real.sq_sqrt hx.1]
  ring

theorem primitive_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt logPrimitive ((log x)^2) x := by
  have h := (((hasDerivAt_id' x).mul ((hasDerivAt_log hx.ne').pow 2)).sub
    ((hasDerivAt_mul_log hx.ne').const_mul 2)).add ((hasDerivAt_id' x).const_mul 2)
  convert h using 1
  · rfl
  norm_num [Pi.pow_apply]
  field_simp
  ring

theorem log_square : (∫ x in (0:ℝ)..1, (log x)^2) = 2 := by
  have hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt logPrimitive ((log x)^2) x :=
    fun _ hx => primitive_deriv hx.1
  have hi : IntervalIntegrable (fun x => (log x)^2) volume 0 1 := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := logPrimitive)
    · simpa only [uIcc_of_le (zero_le_one' ℝ)] using primitive_continuous
    · simpa only [min_eq_left (zero_le_one' ℝ),max_eq_right (zero_le_one' ℝ)] using hd
    · exact fun _ _ => sq_nonneg _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    primitive_continuous hd hi]
  norm_num [logPrimitive]

/-- The scaled positive half gives the mass of the full centred arc by symmetry. -/
theorem density_arc (u : ℝ) :
    2 * (∫ x in (0:ℝ)..u/2, log (1/(2*x))) = primeMass u := by
  simp only [one_div,log_inv]
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_mul_left log (by norm_num : (2:ℝ) ≠ 0),
    mul_zero,show (2:ℝ)*(u/2) = u by ring,integral_log_from_zero]
  simp only [primeMass,one_div,log_inv,smul_eq_mul]
  ring

theorem density_moments :
    2 * (∫ x in (0:ℝ)..1/2, log (1/(2*x))) = 1 ∧
    2 * (∫ x in (0:ℝ)..1/2, (log (1/(2*x)))^2) = 2 := by
  constructor
  · rw [density_arc]
    norm_num [primeMass]
  · simp only [one_div,log_inv,neg_sq]
    rw [intervalIntegral.integral_comp_mul_left (fun x => (log x)^2)
      (by norm_num : (2:ℝ) ≠ 0),mul_zero, mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0),
      log_square,smul_eq_mul]
    norm_num

end
end
end RareEventsOverview
