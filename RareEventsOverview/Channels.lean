module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Reciprocal channel heights and the spatial window

The estimate does not need primality, only a finite number of factors
each at least two. The zero vector may be included in the sum.
-/

namespace RareEventsOverview
open Real
noncomputable section
@[expose] public section

variable {ι : Type} [Fintype ι]

/-- Positive part of the prime-exponent vector, evaluated multiplicatively. -/
def channelA (p : ι → ℝ) (v : ι → ℤ) := ∏ i, p i ^ (v i).toNat

/-- Height of the ratio. -/
def channelHeight (p : ι → ℝ) (v : ι → ℤ) :=
  max (channelA p v) (channelA p (-v))

theorem summable_box :
    Summable (fun v : ι → ℤ => ∏ i, ((3:ℝ)/4)^(v i).natAbs) := by
  classical
  let f := fun z : ℤ => ((3:ℝ)/4)^z.natAbs
  have hf : Summable f := by
    rw [summable_int_iff_summable_nat_and_neg]
    have h := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
    constructor <;> simpa [f] using h
  have h₀ : ∀ i, 0 ≤ f i := fun i => by unfold f; positivity
  refine summable_of_sum_le (c := ∏ _i : ι, ∑' z, f z)
    (fun v => Finset.prod_nonneg (fun _ _ => h₀ _)) ?_
  intro s
  let t := fun i : ι => s.image (fun v => v i)
  have hs : s ⊆ Fintype.piFinset t := by
    intro v hv
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ hv
  calc
    _ ≤ ∑ v ∈ Fintype.piFinset t, ∏ i, f (v i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Finset.prod_nonneg fun _ _ => h₀ _)
    _ = ∏ i, ∑ z ∈ t i, f z := (Finset.prod_univ_sum t (fun _ => f)).symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => h₀ _)
      fun i _ => hf.sum_le_tsum (t i) fun _ _ => h₀ _

theorem height_lower {p : ι → ℝ} (hp : ∀ i, 2 ≤ p i) (v : ι → ℤ) :
    (∏ i, ((4:ℝ)/3)^(v i).natAbs) ≤ channelHeight p v := by
  have hp₀ : ∀ i, 0 < p i := fun i => by linarith [hp i]
  have hpos : ∀ y, 0 < channelA p y :=
    fun y => Finset.prod_pos fun i _ => pow_pos (hp₀ i) _
  have hab : channelA p v * channelA p (-v) ≤ channelHeight p v ^ 2 := by
    rw [sq]
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (hpos _).le
      ((hpos v).le.trans (le_max_left _ _))
  have hs : (∏ i, ((4:ℝ)/3)^(v i).natAbs)^2 ≤ channelA p v * channelA p (-v) := by
    rw [← Finset.prod_pow,channelA,channelA,← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
    intro i _
    rw [← pow_mul,mul_comm, pow_mul, Pi.neg_apply,← pow_add,
      show (v i).toNat + (-(v i)).toNat = (v i).natAbs by omega]
    exact pow_le_pow_left₀ (sq_nonneg _) (by linarith [hp i]) _
  have h₀ : 0 < channelHeight p v := (hpos v).trans_le (le_max_left _ _)
  nlinarith [hs.trans hab]

theorem reciprocal_summable {p : ι → ℝ} (hp : ∀ i, 2 ≤ p i) :
    Summable (fun v : ι → ℤ => (channelHeight p v)⁻¹) := by
  have h₀ (v : ι → ℤ) : 0 < (∏ i, ((4:ℝ)/3)^(v i).natAbs) :=
    Finset.prod_pos fun i _ => by positivity
  apply Summable.of_nonneg_of_le
    (fun v => inv_nonneg.mpr ((h₀ v).le.trans (height_lower hp v))) _ summable_box
  intro v
  have hh := one_div_le_one_div_of_le (h₀ v) (height_lower hp v)
  simpa only [one_div,← Finset.prod_inv_distrib,← inv_pow,inv_div] using hh

theorem window_fits {a b r s : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hs : r < s) :
    (∃ x : ℝ, r < a*x ∧ a*x < s ∧ r < b*x ∧ b*x < s) ↔
      |log (a/b)| < log (s/r) := by
  have hsp := hr.trans hs
  rw [abs_lt,← neg_lt_neg_iff (b:=-log (s/r)) (a:=log (a/b)),neg_neg,← log_inv,
    inv_div,log_lt_log_iff (div_pos hb ha) (div_pos hsp hr),
    log_lt_log_iff (div_pos ha hb) (div_pos hsp hr)]
  constructor
  · rintro ⟨x,h₁,h₂,h₃,h₄⟩
    constructor
    · rw [div_lt_div_iff₀ ha hr]
      nlinarith [mul_lt_mul_of_pos_left h₁ hb,mul_lt_mul_of_pos_left h₄ ha]
    rw [div_lt_div_iff₀ hb hr]
    nlinarith [mul_lt_mul_of_pos_left h₃ ha,mul_lt_mul_of_pos_left h₂ hb]
  rintro ⟨h₁,h₂⟩
  rw [div_lt_div_iff₀ ha hr] at h₁
  rw [div_lt_div_iff₀ hb hr] at h₂
  have hh : max (r/a) (r/b) < min (s/a) (s/b) := by
    rw [max_lt_iff,lt_min_iff,lt_min_iff,div_lt_div_iff_of_pos_right ha,
      div_lt_div_iff_of_pos_right hb,div_lt_div_iff₀ ha hb,div_lt_div_iff₀ hb ha]
    exact ⟨⟨hs, by linarith⟩, by linarith,hs⟩
  obtain ⟨x,hl,hu⟩ := exists_between hh
  rw [max_lt_iff, div_lt_iff₀ ha, div_lt_iff₀ hb] at hl
  rw [lt_min_iff, lt_div_iff₀ ha, lt_div_iff₀ hb] at hu
  exact ⟨x,by linarith,by linarith,by linarith,by linarith⟩

end
end
end RareEventsOverview
