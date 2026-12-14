module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Two tests of a common angular input

Each coordinate takes values in the circle ℝ/ℤ, with Haar probability.
We cut it at −1/2 only to compute the lengths of open arcs. The second test
uses addition on the circle, even when the translated point crosses the cut.
-/

namespace RareEventsOverview
open MeasureTheory Set
open scoped ENNReal

noncomputable section
@[expose] public section

/-- The angular overlap before rescaling by the number of germs. -/
def overlap (a c : ℝ) : ℝ := max (a - |c|) 0

/-- The real representative in the fundamental domain (−1/2,1/2]. -/
def angle (x : UnitAddCircle) : ℝ := (AddCircle.equivIoc 1 (-1/2) x).val

/-- An open arc using the representative in (−1/2,1/2]. -/
def arc (l u : ℝ) : Set UnitAddCircle := angle ⁻¹' Ioo l u

/-- The actual two indicators, retained as counts of the three active
categories (first only, second only, both). The origin means no hit. -/
def category (r d : ℝ) (x : UnitAddCircle) : ℕ × ℕ × ℕ := by
  classical
  exact if x ∈ arc (-r) r then
      if x + (d : UnitAddCircle) ∈ arc (-r) r then (0,0,1) else (1,0,0)
    else if x + (d : UnitAddCircle) ∈ arc (-r) r then (0,1,0) else (0,0,0)

/-- Source category law of one germ with radius a/(2k) and offset c/k. -/
def source (a c : ℝ) (k : ℕ) : Measure (ℕ × ℕ × ℕ) :=
  (volume : Measure UnitAddCircle).map (category (a/(2*k)) (c/k))

end

public section

instance circleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

theorem measurable_angle : Measurable angle :=
  measurable_subtypeVal.comp (AddCircle.measurableEquivIoc 1 (-1/2)).measurable

theorem measurable_arc (l u : ℝ) : MeasurableSet (arc l u) :=
  measurable_angle measurableSet_Ioo

theorem measurable_category (r d : ℝ) : Measurable (category r d) := by
  classical
  have h : MeasurableSet {x : UnitAddCircle | x + (d : UnitAddCircle) ∈ arc (-r) r} :=
    (measurable_id.add measurable_const) (measurable_arc _ _)
  exact Measurable.ite (measurable_arc (-r) r)
    (Measurable.ite h measurable_const measurable_const)
    (Measurable.ite h measurable_const measurable_const)

instance sourceProbability (a c : ℝ) (k : ℕ) : IsProbabilityMeasure (source a c k) :=
  ⟨by rw [source, Measure.map_apply (measurable_category _ _) MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

theorem angle_coe {x : ℝ} (h : x ∈ Ioc (-1/2:ℝ) (-1/2+1)) :
    angle (x : UnitAddCircle) = x := by
  unfold angle
  rw [AddCircle.equivIoc_coe_eq h]

/-- Length of an open arc lying within the chosen fundamental domain.
The formula also handles an empty interval. -/
theorem arc_length {l u : ℝ} (hl : -1/2 ≤ l) (hu : u ≤ 1/2) :
    volume.real (arc l u) = max (u-l) 0 := by
  have he : (((↑) : ℝ → UnitAddCircle) ⁻¹' arc l u) ∩ Ioc (-1/2) (-1/2+1) = Ioo l u := by
    ext x
    simp only [mem_inter_iff, mem_preimage, arc]
    constructor
    · rintro ⟨hx,h⟩
      rwa [angle_coe h] at hx
    · intro hx
      have h : x ∈ Ioc (-1/2:ℝ) (-1/2+1) :=
        ⟨hl.trans_lt hx.1, by linarith [hx.2]⟩
      exact ⟨by rwa [angle_coe h],h⟩
  rw [measureReal_def, AddCircle.add_projection_respects_measure 1 (-1/2) (measurable_arc l u)]
  change (volume ((((↑) : ℝ → UnitAddCircle) ⁻¹' arc l u) ∩ Ioc (-1/2) (-1/2+1))).toReal = _
  rw [he, ← measureReal_def, Real.volume_real_Ioo]

/-- On these scales the shifted test cuts out an ordinary open interval.
Only membership in the short test arc is required of the translated point. -/
theorem shifted_arc {r d : ℝ} (h : r + |d| ≤ 1/2) :
    {x : UnitAddCircle | x + (d : UnitAddCircle) ∈ arc (-r) r} =
      arc (-r-d) (r-d) := by
  have hd := le_abs_self d
  have hd' := neg_le_abs d
  ext x
  change angle (x+(d:UnitAddCircle)) ∈ Ioo (-r) r ↔ angle x ∈ Ioo (-r-d) (r-d)
  constructor
  · intro hx
    obtain ⟨hl,hu⟩ := hx
    have hz : angle (x+(d:UnitAddCircle))-d ∈ Ioc (-1/2:ℝ) (-1/2+1) :=
      ⟨by linarith, by linarith⟩
    have he := angle_coe hz
    rw [AddCircle.coe_sub, show (↑(angle (x+(d:UnitAddCircle))) : UnitAddCircle) =
      x+(d:UnitAddCircle) from AddCircle.coe_equivIoc, add_sub_cancel_right] at he
    rw [he]
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨hl,hu⟩
    have hz : angle x+d ∈ Ioc (-1/2:ℝ) (-1/2+1) := ⟨by linarith [abs_nonneg d],
      by linarith [abs_nonneg d]⟩
    have he := angle_coe hz
    rw [AddCircle.coe_add, show (↑(angle x) : UnitAddCircle) = x from AddCircle.coe_equivIoc] at he
    rw [he]
    exact ⟨by linarith,by linarith⟩

/-- The nonwrapping overlap has length max(2r−|d|,0). -/
theorem overlap_length {r d : ℝ} (h : r + |d| ≤ 1/2) :
    volume.real (arc (-r) r ∩ {x : UnitAddCircle | x + (d:UnitAddCircle) ∈ arc (-r) r}) =
      max (2*r - |d|) 0 := by
  rw [shifted_arc h]
  have hr : r ≤ 1/2 := by linarith [abs_nonneg d]
  have he : arc (-r) r ∩ arc (-r-d) (r-d) = arc (max (-r) (-r-d)) (min r (r-d)) := by
    rw [arc,arc,arc,← preimage_inter,Ioo_inter_Ioo]
  rw [he, arc_length (le_max_of_le_left (by linarith)) (min_le_of_left_le hr)]
  rcases le_total d 0 with hd | hd
  · rw [abs_of_nonpos hd, max_eq_right (by linarith : -r ≤ -r-d),
      min_eq_left (by linarith : r ≤ r-d)]
    congr 1
    ring
  · rw [abs_of_nonneg hd, max_eq_left (by linarith : -r-d ≤ -r),
      min_eq_right (by linarith : r-d ≤ r)]
    congr 1
    ring

end
end
end RareEventsOverview
