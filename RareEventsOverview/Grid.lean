module

public import RareEventsOverview.Cells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# An arbitrary common shift and a deterministic offspring map
-/

namespace RareEventsOverview
open MeasureTheory Set

noncomputable section
@[expose] public section

/-- The probability space of the k independent uniform inputs. -/
def uniformArray (k : ℕ) := Measure.pi (fun _ : Fin k => (volume : Measure UnitAddCircle))

/-- The common shift, retained along with all shifted coordinates. -/
def shift (k : ℕ) (u : UnitAddCircle × (Fin k → UnitAddCircle)) :
    UnitAddCircle × (Fin k → UnitAddCircle) :=
  (u.1,fun i => u.2 i + u.1)

/-- The array of actual category counts in the presence of the shared shift. -/
def observed (a c : ℝ) (k : ℕ) (u : UnitAddCircle × (Fin k → UnitAddCircle)) :
    Fin k → ℕ × ℕ × ℕ :=
  fun i => category (a/(2*k)) (c/k) (u.2 i + u.1)

/-- First spatial band, with index i starting at zero. -/
def grid {k : ℕ} (i : Fin k) : ℝ := 1/4 + ((i.val:ℝ) + 1/2)/(12*k)

/-- A category triple emits a pair of point counts. -/
def offspring (x : ℕ × ℕ × ℕ) : ℕ × ℕ := (x.1 + x.2.2, x.2.1 + x.2.2)

/-- The output measure, keeping multiplicities. Set d = 2 for the original
two bands and d = 3 for the displaced second band. -/
def scatter (d : ℝ) {k : ℕ} (x : Fin k → ℕ × ℕ) : Measure ℝ :=
  ∑ i, ((x i).1 • Measure.dirac (grid i) + (x i).2 • Measure.dirac (d * grid i))

/-- The actual map from triples to the two bands of the paper. -/
def emit {k : ℕ} (x : Fin k → ℕ × ℕ × ℕ) := scatter 2 (offspring ∘ x)

/-- Marginal spatial law of the angular model. -/
def gridSource (a c : ℝ) (k : ℕ) (π : Measure UnitAddCircle) :=
  (π.prod (uniformArray k)).map (fun u => emit (observed a c k u))

/-- Joint spatial law with the shift kept in the observation. -/
def gridJoint (a c : ℝ) (k : ℕ) (π : Measure UnitAddCircle) :=
  (π.prod (uniformArray k)).map (fun u => (u.1, emit (observed a c k u)))

/-- Independent Poisson categories at each germ, with the same offspring rule. -/
def gridTarget (a c : ℝ) (k : ℕ) :=
  (Measure.pi (fun _ : Fin k => target a c k)).map emit

end

public section

instance uniformProbability (k : ℕ) : IsProbabilityMeasure (uniformArray k) := by
  unfold uniformArray
  infer_instance

theorem grid_band {k : ℕ} (i : Fin k) :
    grid i ∈ Ioo (1/4 : ℝ) (1/3) ∧ 2*grid i ∈ Ioo (1/2:ℝ) (2/3) ∧
      3*grid i ∈ Ioo (3/4:ℝ) 1 := by
  have h : (i.val:ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
  have hk : 0 < (k:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) i.val]
  have hl : 1/4 < grid i := by unfold grid; exact lt_add_of_pos_right _ (by positivity)
  have hu : grid i < 1/3 := by
    unfold grid
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
    linarith
  exact ⟨⟨hl,hu⟩,⟨by linarith, by linarith⟩,⟨by linarith, by linarith⟩⟩

theorem grid_injective (k : ℕ) : Function.Injective (@grid k) := by
  intro i j h
  have hk : 0 < (k:ℝ) := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  unfold grid at h
  apply Fin.ext
  have hh := add_left_cancel h
  have hj := (div_left_inj₀ (show (12:ℝ)*k ≠ 0 by positivity)).mp hh
  exact_mod_cast add_right_cancel hj

theorem measurable_shift (k : ℕ) : Measurable (shift k) :=
  measurable_fst.prodMk (Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_snd).add measurable_fst)

theorem measurable_observed (a c : ℝ) (k : ℕ) : Measurable (observed a c k) :=
  Measurable.of_eval fun i => (measurable_category _ _).comp
    (((measurable_pi_apply i).comp measurable_snd).add measurable_fst)

/-- Translation on the full product is independent of the retained variable.
This equality works for every shift law, even an atomic one. -/
theorem shift_law (π : Measure UnitAddCircle) (k : ℕ) :
    (π.prod (uniformArray k)).map (shift k) = π.prod (uniformArray k) := by
  ext s hs
  rw [Measure.map_apply (measurable_shift k) hs, Measure.prod_apply (measurable_shift k hs),
    Measure.prod_apply hs]
  apply lintegral_congr
  intro h
  have hm : MeasurableSet (Prod.mk h ⁻¹' s) :=
    (measurable_const.prodMk measurable_id) hs
  exact (measurePreserving_add_right (Measure.pi (fun _ : Fin k =>
    (volume : Measure UnitAddCircle))) (fun _ => h)).measure_preimage hm.nullMeasurableSet

theorem observed_joint_law (a c : ℝ) (k : ℕ) (π : Measure UnitAddCircle) :
    (π.prod (uniformArray k)).map (fun u => (u.1,observed a c k u)) =
      π.prod (Measure.pi (fun _ : Fin k => source a c k)) := by
  let f := category (a/(2*k)) (c/k)
  let g : (Fin k → UnitAddCircle) → (Fin k → ℕ × ℕ × ℕ) := fun x i => f (x i)
  have hf : Measurable f := measurable_category _ _
  have hg : Measurable g := Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)
  have he : (uniformArray k).map g = Measure.pi (fun _ : Fin k => source a c k) :=
    Measure.pi_map_pi (μ := fun _ : Fin k => (volume : Measure UnitAddCircle))
      (f := fun _ => f) (fun _ => hf.aemeasurable)
  calc
    _ = ((π.prod (uniformArray k)).map (shift k)).map (Prod.map id g) := by
      rw [Measure.map_map (measurable_id.prodMap hg) (measurable_shift k)]
      rfl
    _ = _ := by
      rw [shift_law, ← Measure.map_prod_map π (uniformArray k) measurable_id hg,
        Measure.map_id,he]

theorem observed_law (a c : ℝ) (k : ℕ) (π : Measure UnitAddCircle) [IsProbabilityMeasure π] :
    (π.prod (uniformArray k)).map (observed a c k) =
      Measure.pi (fun _ : Fin k => source a c k) := by
  have h := congrArg (Measure.map Prod.snd) (observed_joint_law a c k π)
  rw [Measure.map_map measurable_snd (measurable_fst.prodMk (measurable_observed a c k)),
    Measure.map_snd_prod] at h
  simp only [measure_univ, one_smul, Function.comp_def] at h
  exact h

/-- Every measurable readout enjoys the product bound, even if it depends on H. -/
theorem joint_readout {β : Type} [MeasurableSpace β] {a c : ℝ} {k : ℕ}
    (π : Measure UnitAddCircle) [IsProbabilityMeasure π] (ha : 0 < a) (hk : a+|c| ≤ k)
    {f : UnitAddCircle × (Fin k → ℕ × ℕ × ℕ) → β} (hf : Measurable f) :
    variation ((π.prod (uniformArray k)).map (fun u => f (u.1,observed a c k u)))
      ((π.prod (Measure.pi (fun _ : Fin k => target a c k))).map f) ≤ errorBound a c k := by
  obtain ⟨h,h'⟩ := common_le ha hk
  have ht := joint_common π k h h' hf
  rw [common_mass ha hk, ← observed_joint_law, Measure.map_map hf
    (measurable_fst.prodMk (measurable_observed a c k))] at ht
  exact ht

theorem marginal_readout {β : Type} [MeasurableSpace β] {a c : ℝ} {k : ℕ}
    (π : Measure UnitAddCircle) [IsProbabilityMeasure π] (ha : 0 < a) (hk : a+|c| ≤ k)
    (f : (Fin k → ℕ × ℕ × ℕ) → β) :
    variation ((π.prod (uniformArray k)).map (fun u => f (observed a c k u)))
      ((Measure.pi (fun _ : Fin k => target a c k)).map f) ≤ errorBound a c k := by
  obtain ⟨h,h'⟩ := common_le ha hk
  have ht := power_common k h h' (measurable_of_countable f)
  rw [common_mass ha hk, ← observed_law a c k π, Measure.map_map (measurable_of_countable f)
    (measurable_observed a c k)] at ht
  exact ht

/-- Proposition 2.1 with the larger parameter range and the product bound. -/
theorem grid_comparison {a c : ℝ} {k : ℕ} (π : Measure UnitAddCircle) [IsProbabilityMeasure π]
    (ha : 0 < a) (hk : a+|c| ≤ k) :
    variation (gridSource a c k π) (gridTarget a c k) ≤ errorBound a c k ∧
    variation (gridJoint a c k π) (π.prod (gridTarget a c k)) ≤ errorBound a c k ∧
    errorBound a c k ≤ (2*a-overlap a c)^2/k := by
  obtain ⟨h,h'⟩ := error_le ha hk
  refine ⟨marginal_readout π ha hk emit,?_,h.trans h'⟩
  have he : Measurable (@emit k) := measurable_of_countable _
  have ht := joint_readout π ha hk (measurable_id.prodMap he)
  rw [← Measure.map_prod_map π _ measurable_id he,Measure.map_id] at ht
  exact ht

end
end
end RareEventsOverview
