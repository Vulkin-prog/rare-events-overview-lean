module

public import RareEventsOverview.Variation
public import RareEventsOverview.Table
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Sharp one-coordinate distance

We compare the four atoms of the source with the probabilities of exactly
zero or one Poisson arrival. A common submeasure and the event of one
arrival give matching bounds.
-/

namespace RareEventsOverview
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable section
@[expose] public section

/-- One independent triple of Poisson counts with rates s, s, t. -/
def triple (s t : ℝ) : Measure (ℕ × ℕ × ℕ) :=
  (poissonMeasure s.toNNReal).prod
    ((poissonMeasure s.toNNReal).prod (poissonMeasure t.toNNReal))

/-- The categorical target for one grid location. -/
def target (a c : ℝ) (k : ℕ) := triple (singleRate a c k) (sharedRate a c k)

/-- A measure on the four possible source vectors. -/
def four (z s t : ℝ) : Measure (ℕ × ℕ × ℕ) :=
  ENNReal.ofReal z • Measure.dirac (0,0,0) +
  ENNReal.ofReal s • Measure.dirac (1,0,0) +
  ENNReal.ofReal s • Measure.dirac (0,1,0) +
  ENNReal.ofReal t • Measure.dirac (0,0,1)

/-- Exact one-coordinate loss at activation probability q. -/
def loss (q : ℝ) := q * (1 - Real.exp (-q))

/-- Independent repetition of the one-coordinate common mass. -/
def errorBound (a c : ℝ) (k : ℕ) := 1 - (1 - loss (active a c k)) ^ k

/-- The mass common to the categorical source and independent Poisson arrivals. -/
def common (a c : ℝ) (k : ℕ) : Measure (ℕ × ℕ × ℕ) :=
  four (1 - active a c k)
    (Real.exp (-active a c k) * singleRate a c k)
    (Real.exp (-active a c k) * sharedRate a c k)

end

public section

instance tripleProbability (s t : ℝ) : IsProbabilityMeasure (triple s t) := by
  unfold triple
  infer_instance

instance targetProbability (a c : ℝ) (k : ℕ) : IsProbabilityMeasure (target a c k) :=
  tripleProbability _ _

instance fourFinite (z s t : ℝ) : IsFiniteMeasure (four z s t) := by
  refine ⟨?_⟩
  simp [four]

theorem four_mass {z s t : ℝ} (hz : 0 ≤ z) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (four z s t).real univ = z+s+s+t := by
  simp [four, measureReal_def, ENNReal.toReal_add, ENNReal.toReal_ofReal hz,
    ENNReal.toReal_ofReal hs, ENNReal.toReal_ofReal ht]

theorem four_le {z s t : ℝ} {μ : Measure (ℕ × ℕ × ℕ)} [IsFiniteMeasure μ]
    (h0 : z ≤ μ.real {(0,0,0)}) (h1 : s ≤ μ.real {(1,0,0)})
    (h2 : s ≤ μ.real {(0,1,0)}) (h3 : t ≤ μ.real {(0,0,1)}) : four z s t ≤ μ := by
  have lift : ∀ (x : ℕ × ℕ × ℕ) (u : ℝ), u ≤ μ.real {x} → ENNReal.ofReal u ≤ μ {x} := by
    intro x u hu
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)] using
      ENNReal.ofReal_le_ofReal hu
  apply le_of_singletons
  intro x
  by_cases hx : x = (0,0,0)
  · subst x
    simpa [four,Measure.dirac_apply] using lift _ _ h0
  by_cases h : x = (1,0,0)
  · subst x
    simpa [four,Measure.dirac_apply] using lift _ _ h1
  by_cases h' : x = (0,1,0)
  · subst x
    simpa [four,Measure.dirac_apply] using lift _ _ h2
  by_cases h'' : x = (0,0,1)
  · subst x
    simpa [four,Measure.dirac_apply] using lift _ _ h3
  simp [four,Ne.symm hx,Ne.symm h,Ne.symm h',Ne.symm h'']

theorem source_four {a c : ℝ} {k : ℕ} (ha : 0 < a) (hk : a+|c| ≤ k) :
    source a c k = four (1-active a c k) (singleRate a c k) (sharedRate a c k) := by
  obtain ⟨_,hs,ht,_,hq,hr⟩ := rates ha hk
  obtain ⟨h0,h1,h2,h3⟩ := source_table ha hk
  symm
  apply Measure.eq_of_le_of_measure_univ_eq (four_le h0.ge h1.ge h2.ge h3.ge)
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp
  change (four _ _ _).real univ = (source _ _ _).real univ
  rw [four_mass (sub_nonneg.mpr hq) hs ht, probReal_univ]
  linarith

theorem triple_table {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (triple s t).real {(0,0,0)} = Real.exp (-(2*s+t)) ∧
    (triple s t).real {(1,0,0)} = Real.exp (-(2*s+t))*s ∧
    (triple s t).real {(0,1,0)} = Real.exp (-(2*s+t))*s ∧
    (triple s t).real {(0,0,1)} = Real.exp (-(2*s+t))*t := by
  simp only [triple, ← singleton_prod_singleton, measureReal_prod_prod,
    poissonMeasure_real_singleton, Real.coe_toNNReal s hs, Real.coe_toNNReal t ht,
    show -(2*s+t) = -s + (-s + -t) by ring, Real.exp_add]
  refine ⟨?_,?_,?_,?_⟩ <;> norm_num <;> ring

theorem target_table {a c : ℝ} {k : ℕ} (ha : 0 < a) (hk : a+|c| ≤ k) :
    (target a c k).real {(0,0,0)} = Real.exp (-active a c k) ∧
    (target a c k).real {(1,0,0)} = Real.exp (-active a c k)*singleRate a c k ∧
    (target a c k).real {(0,1,0)} = Real.exp (-active a c k)*singleRate a c k ∧
    (target a c k).real {(0,0,1)} = Real.exp (-active a c k)*sharedRate a c k := by
  obtain ⟨_,hs,ht,_,_,hr⟩ := rates ha hk
  rw [hr]
  exact triple_table hs ht

theorem common_mass {a c : ℝ} {k : ℕ} (ha : 0 < a) (hk : a+|c| ≤ k) :
    (common a c k).real univ = 1 - loss (active a c k) := by
  obtain ⟨_,hs,ht,_,hq,hr⟩ := rates ha hk
  rw [common,four_mass (sub_nonneg.mpr hq) (mul_nonneg (Real.exp_pos _).le hs)
    (mul_nonneg (Real.exp_pos _).le ht),loss,hr]
  ring

theorem common_le {a c : ℝ} {k : ℕ} (ha : 0 < a) (hk : a+|c| ≤ k) :
    common a c k ≤ source a c k ∧ common a c k ≤ target a c k := by
  obtain ⟨_,hs,ht,hq,_,_⟩ := rates ha hk
  obtain ⟨h0,h1,h2,h3⟩ := source_table ha hk
  obtain ⟨e0,e1,e2,e3⟩ := target_table ha hk
  have hh := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq.le)
  exact ⟨four_le h0.ge ((mul_le_of_le_one_left hs hh).trans h1.ge)
    ((mul_le_of_le_one_left hs hh).trans h2.ge) ((mul_le_of_le_one_left ht hh).trans h3.ge),
    four_le (by rw [e0]; linarith [Real.add_one_le_exp (-active a c k)]) e1.ge e2.ge e3.ge⟩

theorem one_mass (μ : Measure (ℕ × ℕ × ℕ)) [IsFiniteMeasure μ] :
    μ.real ({(1,0,0)} ∪ {(0,1,0)} ∪ {(0,0,1)}) =
      μ.real {(1,0,0)} + μ.real {(0,1,0)} + μ.real {(0,0,1)} := by
  rw [measureReal_union (by simp) (measurableSet_singleton _),
    measureReal_union (by simp) (measurableSet_singleton _)]

/-- The three active single-arrival vectors witness the sharp distance. -/
theorem one_distance {a c : ℝ} {k : ℕ} (ha : 0 < a) (hk : a+|c| ≤ k) :
    variation (source a c k) (target a c k) = loss (active a c k) := by
  obtain ⟨h,h'⟩ := common_le ha hk
  refine le_antisymm ?_ ?_
  · have hh := variation_le_of_common h h'
    rwa [common_mass ha hk, sub_sub_cancel] at hh
  · have hd := event_le (source a c k) (target a c k)
      (s := {(1,0,0)} ∪ {(0,1,0)} ∪ {(0,0,1)}) (by measurability)
    obtain ⟨_,h1,h2,h3⟩ := source_table ha hk
    obtain ⟨_,e1,e2,e3⟩ := target_table ha hk
    rw [one_mass,one_mass,h1,h2,h3,e1,e2,e3] at hd
    refine le_trans (le_of_eq ?_) hd
    rw [loss,(rates ha hk).2.2.2.2.2]
    ring

theorem loss_bounds {q : ℝ} (h : 0 ≤ q) :
    0 ≤ loss q ∧ loss q ≤ q^2 := by
  rw [loss]
  refine ⟨mul_nonneg h (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h))),?_⟩
  rw [sq]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-q)]) h

theorem error_le {a c : ℝ} {k : ℕ} (ha : 0 < a) (hk : a+|c| ≤ k) :
    errorBound a c k ≤ k * loss (active a c k) ∧
    k * loss (active a c k) ≤ (2*a-overlap a c)^2/k := by
  obtain ⟨hp,_,_,h0,h1,_⟩ := rates ha hk
  have hb := (loss_bounds h0.le).2
  constructor
  · have hh : -2 ≤ -loss (active a c k) := by nlinarith
    have hu := one_add_mul_le_pow hh k
    unfold errorBound
    rw [sub_eq_add_neg (1:ℝ) (loss _)]
    linarith
  · refine (mul_le_mul_of_nonneg_left hb hp.le).trans (le_of_eq ?_)
    unfold active
    field_simp

end
end
end RareEventsOverview
