module

public import RareEventsOverview.PoissonMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Arrivals versus occupied sites
-/

namespace RareEventsOverview
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable section
@[expose] public section

/-- Bernoulli law on natural counts, with success parameter in [0,1]. -/
def bern (q : ℝ) : Measure ℕ :=
  ENNReal.ofReal (1-q) • Measure.dirac 0 + ENNReal.ofReal q • Measure.dirac 1

/-- Number of arrivals at one site, before the offspring map. -/
def arrivals (x : ℕ × ℕ × ℕ) := x.1+x.2.1+x.2.2

/-- One if the site is occupied, zero otherwise. -/
def occupied : ℕ × ℕ × ℕ → ℝ :=
  ({(0,0,0)}ᶜ : Set (ℕ × ℕ × ℕ)).indicator 1

end

public section

theorem bern_prob {q : ℝ} (h : 0 ≤ q) (h' : q ≤ 1) : IsProbabilityMeasure (bern q) := by
  constructor
  simp [bern,← ENNReal.ofReal_add (sub_nonneg.mpr h') h]

theorem bern_distance {q : ℝ} (h : 0 ≤ q) (h' : q ≤ 1) :
    variation (bern q) (poissonMeasure q.toNNReal) = loss q := by
  have := bern_prob h h'
  let r := q * Real.exp (-q)
  let γ : Measure ℕ := ENNReal.ofReal (1-q) • Measure.dirac 0 + ENNReal.ofReal r • Measure.dirac 1
  have hr : 0 ≤ r := mul_nonneg h (Real.exp_pos _).le
  have h0 := sub_nonneg.mpr h'
  have hz : (poissonMeasure q.toNNReal).real {0} = Real.exp (-q) := by
    simp [poissonMeasure_real_singleton,Real.coe_toNNReal _ h]
  have ho : (poissonMeasure q.toNNReal).real {1} = r := by
    simp [poissonMeasure_real_singleton,Real.coe_toNNReal _ h,r,mul_comm]
  have hb : (bern q).real {1} = q := by
    simp [bern,measureReal_def, ENNReal.toReal_ofReal h]
  have hh : γ.real univ = 1-q+r := by
    simp [γ,measureReal_def,ENNReal.toReal_add,ENNReal.toReal_ofReal hr,
      ENNReal.toReal_ofReal h0]
  have hγ : γ ≤ bern q := by
    apply add_le_add le_rfl
    have hu : r ≤ q := mul_le_of_le_one_right h (Real.exp_le_one_iff.mpr (by linarith))
    intro s
    simp only [smul_apply,smul_eq_mul]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hu) _
  have he : γ ≤ poissonMeasure q.toNNReal := by
    apply le_of_singletons
    intro n
    have := isFiniteMeasure_of_le (bern q) hγ
    apply (ENNReal.toReal_le_toReal (measure_ne_top γ _) (measure_ne_top _ _)).mp
    change γ.real {n} ≤ (poissonMeasure q.toNNReal).real {n}
    by_cases h₀ : n = 0
    · subst n
      rw [hz]
      simp [γ,measureReal_def,ENNReal.toReal_ofReal h0]
      linarith [Real.add_one_le_exp (-q)]
    by_cases h₁ : n = 1
    · subst n
      rw [ho]
      simp [γ,measureReal_def,ENNReal.toReal_ofReal hr]
    simp [γ,measureReal_def,Ne.symm h₀,Ne.symm h₁,ENNReal.toReal_nonneg]
  have hu := variation_le_of_common hγ he
  have hl := event_le (bern q) (poissonMeasure q.toNNReal) (measurableSet_singleton 1)
  rw [hh] at hu
  rw [ho,hb] at hl
  change _ ≤ 1-(1-q+q*Real.exp (-q)) at hu
  change q-q*Real.exp (-q) ≤ _ at hl
  unfold loss
  linarith

theorem four_arrivals {z s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (four z s t).map arrivals =
      ENNReal.ofReal z • Measure.dirac 0 + ENNReal.ofReal (2*s+t) • Measure.dirac 1 := by
  have h := measurable_of_countable arrivals
  simp only [four, Measure.map_add _ _ h, Measure.map_smul _ h.aemeasurable, Measure.map_dirac,
    arrivals,Nat.zero_add,Nat.add_zero, two_mul, ENNReal.ofReal_add hs (add_nonneg hs ht),
    ENNReal.ofReal_add hs ht,add_smul,add_assoc]

theorem triple_arrivals {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (triple s t).map arrivals = poissonMeasure (2*s+t).toNNReal := by
  let μ := poissonMeasure s.toNNReal
  let ν := poissonMeasure t.toNNReal
  let A : ℕ × ℕ → ℕ := fun x => x.1+x.2
  have h : (μ.prod ν).map A = poissonMeasure (s+t).toNNReal := by
    rw [Real.toNNReal_add hs ht]
    exact poissonMeasure_conv_poissonMeasure _ _
  have he : (μ.prod (μ.prod ν)).map arrivals = (μ.prod ((μ.prod ν).map A)).map A := by
    have hi := Measure.map_prod_map μ (μ.prod ν) measurable_id (measurable_of_countable A)
    rw [Measure.map_id] at hi
    rw [hi,Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    congr 1
    ext x
    simp [A,arrivals,add_assoc]
  rw [h] at he
  rw [show 2*s+t = s+(s+t) by ring,Real.toNNReal_add hs (add_nonneg hs ht)]
  exact he.trans (poissonMeasure_conv_poissonMeasure _ _)

theorem one_arrival_laws {a c : ℝ} {k : ℕ} (ha : 0 < a) (hk : a+|c| ≤ k) :
    (source a c k).map arrivals = bern (active a c k) ∧
    (target a c k).map arrivals = poissonMeasure (active a c k).toNNReal := by
  obtain ⟨_,hs,ht,_,_,he⟩ := rates ha hk
  rw [source_four ha hk,four_arrivals hs ht,he]
  exact ⟨rfl,triple_arrivals hs ht⟩

/-- The expected numbers of arrivals and of occupied sites are different. -/
theorem target_occupancy {a c : ℝ} {k : ℕ} (ha : 0 < a) (hk : a+|c| ≤ k) :
    (∫ x, (arrivals (aggregate x):ℝ) ∂Measure.pi (fun _ : Fin k => target a c k)) =
      2*a-overlap a c ∧
    (∫ x, sumSites k occupied x ∂Measure.pi (fun _ : Fin k => target a c k)) =
      k * (1-Real.exp (-active a c k)) ∧
    (k:ℝ) * (1-Real.exp (-active a c k)) < 2*a-overlap a c := by
  obtain ⟨hp,_,_,hq,_,_⟩ := rates ha hk
  have hv : (k:ℝ) * active a c k = 2*a-overlap a c := mul_div_cancel₀ _ hp.ne'
  refine ⟨?_,?_,?_⟩
  · obtain ⟨h0,h1,_⟩ := overlap_bounds ha.le c
    have he : (combined a c).map arrivals = poissonMeasure (2*a-overlap a c).toNNReal := by
      rw [combined,triple_arrivals (sub_nonneg.mpr h1) h0]
      congr 2
      ring
    rw [← aggregate_law ha hk,Measure.map_map (measurable_of_countable _)
      (measurable_of_countable _)] at he
    have hu := poisson_mean (2*a-overlap a c).toNNReal
    rw [← he,integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable,Real.coe_toNNReal _ (by linarith)] at hu
    exact hu
  · have hm := (measurableSet_singleton ((0,0,0) : ℕ × ℕ × ℕ)).compl
    have hmem : MemLp occupied 2 (target a c k) :=
      (memLp_const (1:ℝ)).indicator hm.nullMeasurableSet
    rw [sites_mean k hmem,occupied,integral_indicator_one hm,
      probReal_compl_eq_one_sub (measurableSet_singleton _),(target_table ha hk).1]
  · rw [← hv]
    exact mul_lt_mul_of_pos_left
      (by linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hq.ne')]) hp

end
end
end RareEventsOverview
