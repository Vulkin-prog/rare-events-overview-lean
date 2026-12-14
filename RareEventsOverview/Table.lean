module

public import RareEventsOverview.Angles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The four cells, including the endpoint a+|c| = k

Translate to the midpoint of the two arcs before cutting the circle.
This uses half the angular displacement on either side of the origin.
-/

namespace RareEventsOverview
open MeasureTheory Set
noncomputable section

@[expose] public section

/-- Per-germ rate of either single-hit category. -/
def singleRate (a c : ℝ) (k : ℕ) := (a-overlap a c)/k

/-- Per-germ rate of simultaneous hits. -/
def sharedRate (a c : ℝ) (k : ℕ) := overlap a c/k

/-- Probability of at least one hit at a germ, on the stated scales. -/
def active (a c : ℝ) (k : ℕ) := (2*a-overlap a c)/k

theorem overlap_bounds {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    0 ≤ overlap a c ∧ overlap a c ≤ a ∧ a-|c| ≤ overlap a c :=
  ⟨le_max_right _ _,max_le (by linarith [abs_nonneg c]) ha, le_max_left _ _⟩

theorem rates {a c : ℝ} {k : ℕ} (ha : 0 < a) (hk : a + |c| ≤ k) :
    0 < (k:ℝ) ∧ 0 ≤ singleRate a c k ∧ 0 ≤ sharedRate a c k ∧
    0 < active a c k ∧ active a c k ≤ 1 ∧
    active a c k = 2*singleRate a c k+sharedRate a c k := by
  obtain ⟨h0,h1,h2⟩ := overlap_bounds ha.le c
  have hp : 0 < (k:ℝ) := by linarith [abs_nonneg c]
  unfold singleRate sharedRate active
  exact ⟨hp,div_nonneg (by linarith) hp.le,div_nonneg h0 hp.le,
    div_pos (by linarith) hp,(div_le_one hp).mpr (by linarith),by ring⟩

/-- Angular overlap under the relaxed no-wrap condition. -/
theorem midpoint_overlap {r d : ℝ} (h : 2*r + |d| ≤ 1) :
    volume.real (arc (-r) r ∩ {x : UnitAddCircle | x + (d:UnitAddCircle) ∈ arc (-r) r}) =
      max (2*r - |d|) 0 := by
  let L := arc (-r) r
  let U := {x : UnitAddCircle | x + (d:UnitAddCircle) ∈ L}
  have hm : MeasurableSet (L ∩ U) := (measurable_arc _ _).inter
    ((measurable_id.add measurable_const) (measurable_arc _ _))
  have hs : r + |d/2| ≤ 1/2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith
  have ht : r + |-(d/2)| ≤ 1/2 := by rwa [abs_neg]
  let f : UnitAddCircle → UnitAddCircle := fun x => x + ((-(d/2):ℝ) : UnitAddCircle)
  have he : f ⁻¹' U = {x : UnitAddCircle | x + ((d/2:ℝ):UnitAddCircle) ∈ L} := by
    ext x
    change x + ((-(d/2):ℝ) : UnitAddCircle) + (d:UnitAddCircle) ∈ L ↔ _
    rw [add_assoc, ← AddCircle.coe_add, show -(d/2)+d = d/2 by ring]
    rfl
  change volume.real (L ∩ U) = _
  have hmp : MeasurePreserving f volume volume := measurePreserving_add_right _ _
  rw [← hmp.measureReal_preimage hm.nullMeasurableSet,preimage_inter,he]
  change volume.real ({x : UnitAddCircle | x + ((-(d/2):ℝ):UnitAddCircle) ∈ arc (-r) r} ∩
    {x : UnitAddCircle | x + ((d/2:ℝ):UnitAddCircle) ∈ arc (-r) r}) = _
  rw [shifted_arc ht,shifted_arc hs,arc,arc,← preimage_inter,Ioo_inter_Ioo]
  have hr : r ≤ 1/2 := by linarith [abs_nonneg d]
  have hd := le_abs_self d
  have hd' := neg_le_abs d
  rw [show angle ⁻¹' Ioo _ _ = arc (max (-r - -(d/2)) (-r-d/2))
      (min (r - -(d/2)) (r-d/2)) from rfl,
    arc_length (le_max_of_le_left (by linarith)) (min_le_of_left_le (by linarith))]
  rcases le_total d 0 with hd | hd
  · rw [abs_of_nonpos hd,max_eq_right (by linarith : -r - -(d/2) ≤ -r - d/2),
      min_eq_left (by linarith : r - -(d/2) ≤ r - d/2)]
    congr 1
    ring
  · rw [abs_of_nonneg hd,max_eq_left (by linarith : -r - d/2 ≤ -r - -(d/2)),
      min_eq_right (by linarith : r - d/2 ≤ r - -(d/2))]
    congr 1
    ring

end

private theorem cells (r d : ℝ) :
    let A := arc (-r) r
    let B := {x : UnitAddCircle | x + (d:UnitAddCircle) ∈ A}
    category r d ⁻¹' {(0,0,0)} = (A ∪ B)ᶜ ∧
    category r d ⁻¹' {(1,0,0)} = A \ B ∧
    category r d ⁻¹' {(0,1,0)} = B \ A ∧
    category r d ⁻¹' {(0,0,1)} = A ∩ B := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> ext x <;> by_cases hx : x ∈ arc (-r) r <;>
    by_cases hy : x + (d:UnitAddCircle) ∈ arc (-r) r <;> simp [category,hx,hy]

public section

/-- The probability table is derived from the two modular tests, without a
discrete-law assumption. All categories, including inactivity, are present. -/
theorem source_table {a c : ℝ} {k : ℕ} (ha : 0 < a) (hk : a+|c| ≤ k) :
    (source a c k).real {(0,0,0)} = 1-active a c k ∧
    (source a c k).real {(1,0,0)} = singleRate a c k ∧
    (source a c k).real {(0,1,0)} = singleRate a c k ∧
    (source a c k).real {(0,0,1)} = sharedRate a c k := by
  have hp := (rates ha hk).1
  let r := a/(2*k)
  let d := c/k
  let A := arc (-r) r
  let B := {x : UnitAddCircle | x + (d:UnitAddCircle) ∈ A}
  have hid : 2*r = a/k := by unfold r; ring
  have hd : |d| = |c|/k := by unfold d; rw [abs_div,abs_of_pos hp]
  have hrd : 2*r + |d| ≤ 1 := by rw [hid,hd,← add_div]; exact (div_le_one hp).mpr hk
  have hr : r ≤ 1/2 := by linarith [abs_nonneg d]
  have hmA : MeasurableSet A := measurable_arc _ _
  have hmB : MeasurableSet B := (measurable_id.add measurable_const) hmA
  have hA : volume.real A = a/k := by
    have hr' : 0 < r := by unfold r; positivity
    rw [show A = arc (-r) r from rfl,arc_length (by linarith) hr,
      max_eq_left (by linarith : 0 ≤ r - -r)]
    linarith
  have hB : volume.real B = a/k :=
    ((measurePreserving_add_right volume (d:UnitAddCircle)).measureReal_preimage
      hmA.nullMeasurableSet).trans hA
  have hAB : volume.real (A ∩ B) = sharedRate a c k := by
    rw [show volume.real (A ∩ B) = _ from midpoint_overlap hrd, hid, hd,
      ← sub_div, ← show (0:ℝ) / k = 0 from zero_div _,
      max_div_div_right hp.le]
    rfl
  have hU := measureReal_union_add_inter (μ:=volume) (s:=A) hmB
  have hF := measureReal_inter_add_sdiff (μ:=volume) (s:=A) hmB
  have hS := measureReal_inter_add_sdiff (μ:=volume) (s:=B) hmA
  rw [inter_comm B A] at hS
  have hq : active a c k = a/k+a/k-sharedRate a c k := by unfold active sharedRate; ring
  have hs : singleRate a c k = a/k-sharedRate a c k := by unfold singleRate sharedRate; ring
  obtain ⟨e0,e1,e2,e3⟩ := cells r d
  unfold source
  simp only [map_measureReal_apply (measurable_category _ _) (measurableSet_singleton _)]
  rw [e0,e1,e2,e3,probReal_compl_eq_one_sub (hmA.union hmB)]
  exact ⟨by linarith, by linarith, by linarith, hAB⟩

end
end
end RareEventsOverview
