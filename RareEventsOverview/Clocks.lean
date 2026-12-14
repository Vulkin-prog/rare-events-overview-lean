module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Physical and logarithmic clocks

These lemmas concern the choice of parameters in Section 4.3. The stochastic
functional limit itself is quoted there from a separate paper.
-/

namespace RareEventsOverview
open MeasureTheory Real Set Filter Topology
noncomputable section

@[expose] public section

/-- Natural logarithm of the terminal size. -/
def logSize (m : ℕ) := log (m:ℝ)

/-- The square-root scale in the unconditional example. -/
def clockScale (m : ℕ) := √(logSize m * log (logSize m))

/-- The subtracted number of levels in the length cutoff. -/
def cutSteps (m : ℕ) := ⌊clockScale m / (4 * log 2)⌋₊

/-- Retained length threshold L. -/
def cutLength (m : ℕ) := ⌊logSize m / log 2⌋₊ - cutSteps m

/-- Last possible start index n. -/
def horizon (m : ℕ) := m - cutLength m

/-- The Poisson intensity n times the probability of one start. -/
def intensity (m : ℕ) : ℝ := (horizon m:ℝ) / 2^cutLength m

/-- Integer initial time for observing the pre-existing history. -/
def initial (m : ℕ) := ⌊(horizon m:ℝ) * exp (-clockScale m/8)⌋₊

/-- Number of continuous doublings. -/
def duration (m : ℕ) := log ((horizon m:ℝ)/initial m) / log 2

/-- Number of logarithmic shells. -/
def shells (m : ℕ) := ⌈duration m * (1+duration m)^2 * logSize m⌉₊

/-- Width of one logarithmic shell. -/
def mesh (m : ℕ) := duration m / shells m

/-- Uniform quantitative estimates are convenient above this explicit threshold. -/
def large (m : ℕ) := 10 ≤ logSize m ∧ 40 ≤ clockScale m ∧
  16 * log (logSize m) ≤ logSize m

theorem beta_bounds : 1/2 < log 2 ∧ log 2 < 1 :=
  ⟨by linarith [log_two_gt_d9],by linarith [log_two_lt_d9]⟩

/-- The physical average as a weighted logarithmic average. It covers
step paths and hence allows deterministic tie-breaking histories. -/
theorem physical_clock (g : ℝ → ℝ) {m : ℝ} (hm : 0 < m) (T : ℝ) :
    (∫ x in m..m*2^T, g x) / (m*2^T-m) =
    log 2 / (2^T-1) * (∫ v in (0:ℝ)..T, 2^v * g (m*2^v)) := by
  let f := fun v : ℝ => m * (2:ℝ)^v
  let d := fun v : ℝ => m * ((2:ℝ)^v * log 2)
  have hc : Continuous f := by unfold f; fun_prop
  have hd : ∀ v : ℝ, HasDerivAt f (d v) v := by
    intro v
    have h := (((hasDerivAt_id' v).const_mul (log 2)).exp).const_mul m
    simpa [f,d,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)] using h
  have he := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := T) (g := g) hc.continuousOn (fun v _ => hd v)
    (fun v _ => by unfold d; have : 0 < log 2 := (by linarith [beta_bounds.1]); positivity)
  have he' : (fun v => (g ∘ f) v * d v) =
      fun v : ℝ => (m*log 2)*(2^v*g (m*2^v)) := by
    ext v
    unfold f d
    simp only [Function.comp_apply]
    ring
  rw [he',intervalIntegral.integral_const_mul,
    show f 0 = m by simp [f],show f T = m*2^T by rfl] at he
  rw [← he,show m*2^T-m = m*(2^T-1) by ring, mul_assoc,
    mul_div_mul_left _ _ hm.ne',div_mul_eq_mul_div]

theorem log_size_grows : Tendsto logSize atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem log_power_small (r : ℕ) :
    Tendsto (fun m => log (logSize m)^r/logSize m) atTop (𝓝 0) := by
  simpa only [one_mul,add_zero,Function.comp_def] using
    (tendsto_pow_log_div_mul_add_atTop 1 0 r one_ne_zero).comp log_size_grows

theorem clock_grows : Tendsto clockScale atTop atTop := by
  refine tendsto_sqrt_atTop.comp (tendsto_atTop_mono' atTop ?_ log_size_grows)
  filter_upwards [log_size_grows.eventually_ge_atTop 0,
    (tendsto_log_atTop.comp log_size_grows).eventually_ge_atTop 1] with m h h'
  exact le_mul_of_one_le_right h h'

theorem eventually_large : ∀ᶠ m in atTop, large m := by
  filter_upwards [log_size_grows.eventually_ge_atTop 10, clock_grows.eventually_ge_atTop 40,
    (log_power_small 1).eventually_le_const (by norm_num : (0:ℝ) < 1/16)] with m h w r
  have hp : 0 < logSize m := by linarith
  rw [pow_one,div_le_iff₀ hp] at r
  exact ⟨h,w,by linarith⟩

theorem scale_square {m : ℕ} (hm : large m) :
    clockScale m ^ 2 = logSize m * log (logSize m) := by
  unfold clockScale
  exact sq_sqrt (mul_nonneg (by linarith [hm.1]) (log_nonneg (by linarith [hm.1])))

theorem scale_le {m : ℕ} (hm : large m) : clockScale m ≤ logSize m / 4 := by
  have h := mul_le_mul_of_nonneg_left hm.2.2 (by linarith [hm.1] : 0 ≤ logSize m)
  nlinarith [scale_square hm,hm.1]

theorem size_lower {m : ℕ} (hm : large m) :
    0 < (m:ℝ) ∧ logSize m ^ 6 ≤ exp (logSize m / 2) ∧ 4 * logSize m ≤ (m:ℝ) := by
  obtain ⟨h,_,l⟩ := hm
  have hp : 0 < logSize m := by linarith
  have hpos : 0 < (m:ℝ) := by
    by_contra! h'
    have hz : (m:ℝ) = 0 := le_antisymm h' (by positivity)
    norm_num [logSize,hz] at h
  have he : logSize m ^ 6 ≤ exp (logSize m / 2) := by
    rw [← log_le_iff_le_exp (by positivity),log_pow]
    norm_num
    linarith
  have hpow : logSize m ^ 2 ≤ logSize m ^ 6 :=
    pow_le_pow_right₀ (by linarith) (by decide)
  refine ⟨hpos,he,(show 4*logSize m ≤ logSize m^2 by nlinarith).trans
    (hpow.trans (he.trans ?_))⟩
  exact (exp_le_exp.mpr (by linarith : logSize m/2 ≤ logSize m)).trans_eq (exp_log hpos)

theorem cut_bounds {m : ℕ} (hm : large m) :
    1 ≤ cutLength m ∧ (cutLength m:ℝ) ≤ 2*logSize m ∧
    |(cutLength m:ℝ)*log 2 - (logSize m-clockScale m/4)| ≤ 1 := by
  have h := hm.1
  have w := hm.2.1
  obtain ⟨hl,hu⟩ := beta_bounds
  have hp : 0 < log 2 := by linarith
  have hu₁ := (le_div_iff₀ hp).mp
    (Nat.floor_le (show 0 ≤ logSize m/log 2 by exact div_nonneg (by linarith) hp.le))
  have hl₁ := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (logSize m/log 2))
  have hu₂ := (le_div_iff₀ (by positivity : 0 < 4*log 2)).mp
    (Nat.floor_le (show 0 ≤ clockScale m/(4*log 2) from
      div_nonneg (by linarith) (by positivity)))
  have hl₂ := (div_lt_iff₀ (by positivity : 0 < 4*log 2)).mp
    (Nat.lt_floor_add_one (clockScale m/(4*log 2)))
  have hlt : cutSteps m < ⌊logSize m / log 2⌋₊ := by
    unfold cutSteps
    by_contra! hc
    have hu' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hp.le
    linarith [scale_le hm]
  refine ⟨Nat.sub_pos_of_lt hlt,?_⟩
  have hlow : 0 ≤ (⌊logSize m / log 2⌋₊:ℝ) := Nat.cast_nonneg _
  rw [cutLength,Nat.cast_sub hlt.le,cutSteps]
  constructor
  · have hh := Nat.cast_nonneg (α := ℝ) ⌊clockScale m / (4*log 2)⌋₊
    nlinarith
  · rw [abs_le]
    constructor <;> linarith

end
end
end RareEventsOverview
