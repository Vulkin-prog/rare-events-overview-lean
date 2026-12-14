module

public import RareEventsOverview.Channels
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith

/-!
# The deterministic tail step in the overlap criterion

An eventual lower bound at every level strictly below τ expresses the
liminf condition even when some rescaled shifts go to positive infinity.
-/

namespace RareEventsOverview
open Filter Topology
noncomputable section
@[expose] public section

/-- Weighted deficit of the intervals for a displacement function. -/
def weightedGap {α : Type} (w : α → ℝ) (τ : ℝ) (x : ℕ → α → ℝ) (n : ℕ) :=
  ∑' i, max (τ - x n i) 0 * w i

theorem weighted_gap_iff {α : Type} {w : α → ℝ} (hw : ∀ i, 0 < w i) (hs : Summable w)
    {τ : ℝ} (ht : 0 ≤ τ) {x : ℕ → α → ℝ} (hx : ∀ n i, 0 ≤ x n i) :
    Tendsto (weightedGap w τ x) atTop (𝓝 0) ↔
      ∀ i, ∀ b < τ, ∀ᶠ n in atTop, b < x n i := by
  let f := fun n i => max (τ - x n i) 0 * w i
  have hn : ∀ n i, 0 ≤ f n i := fun n i => mul_nonneg (le_max_right _ _) (hw i).le
  have he : ∀ n i, f n i ≤ τ * w i :=
    fun n i => mul_le_mul_of_nonneg_right (max_le (by linarith [hx n i]) ht) (hw i).le
  have hf : ∀ n, Summable (f n) := fun n =>
    Summable.of_nonneg_of_le (hn n) (he n) (hs.mul_left τ)
  constructor
  · intro h i b hb
    have hu := (tendsto_order.mp h).2 ((τ-b)*w i) (mul_pos (sub_pos.mpr hb) (hw i))
    filter_upwards [hu] with n hh
    have hl := ((hf n).le_tsum i (fun j _ => hn n j)).trans_lt hh
    have h' := (mul_lt_mul_iff_left₀ (hw i)).mp hl
    linarith [(le_max_left (τ - x n i) 0).trans_lt h']
  intro h
  have hc : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 0) := by
    intro i
    have hc' : Tendsto (fun n => max (τ-x n i) 0) atTop (𝓝 0) := by
      refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun _ =>
        hb.trans_le (le_max_right _ _),?_⟩
      intro b hb
      filter_upwards [h i (τ-b) (by linarith)] with n hn'
      exact max_lt (by linarith) hb
    simpa [f] using hc'.mul_const (w i)
  have he' : ∀ᶠ n in atTop, ∀ i, ‖f n i‖ ≤ τ * w i := by
    refine Eventually.of_forall fun n i => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (hn n i)]
    exact he n i
  change Tendsto (fun n => ∑' i, f n i) atTop (𝓝 0)
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
    (f:=f) (g:=fun _ => 0) (hs.mul_left τ) hc he'

theorem channel_gap_iff {ι : Type} [Fintype ι] {p : ι → ℝ} (hp : ∀ i, 2 ≤ p i)
    {τ : ℝ} (ht : 0 ≤ τ)
    {x : ℕ → {v : ι → ℤ // v ≠ 0} → ℝ} (hx : ∀ n i, 0 ≤ x n i) :
    Tendsto (weightedGap (fun v => (channelHeight p v.val)⁻¹) τ x) atTop (𝓝 0) ↔
      ∀ i, ∀ b < τ, ∀ᶠ n in atTop, b < x n i := by
  refine weighted_gap_iff (fun v => inv_pos.mpr ?_) ((reciprocal_summable hp).subtype _) ht hx
  exact lt_of_lt_of_le (Finset.prod_pos fun _ _ => by positivity) (height_lower hp v.val)

end
end
end RareEventsOverview
