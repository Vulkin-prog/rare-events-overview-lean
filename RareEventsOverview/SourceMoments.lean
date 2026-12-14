module

public import RareEventsOverview.Voids
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Exact finite-source moments

All integrals and variances use the actual probability laws. The calculation
uses the four-atom source at one site and variance additivity only across sites.
-/

namespace RareEventsOverview
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable section
@[expose] public section

/-- Count the first family as a real-valued random variable. -/
def firstCount (x : ℕ × ℕ) : ℝ := x.1

/-- Count the second family as a real-valued random variable. -/
def secondCount (x : ℕ × ℕ) : ℝ := x.2

/-- Add independently over k sites. -/
def sumSites {α : Type} (k : ℕ) (f : α → ℝ) (x : Fin k → α) := ∑ i, f (x i)

end

public section

theorem four_mem (z s t : ℝ) (f : ℕ × ℕ × ℕ → ℝ) :
    MemLp f 2 (four z s t) := by
  have h : ∀ (u : ℝ) (x : ℕ × ℕ × ℕ), MemLp f 2 (ENNReal.ofReal u • Measure.dirac x) :=
    fun u x => (memLp_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  exact (((h _ _).add_measure (h _ _)).add_measure (h _ _)).add_measure (h _ _)

theorem four_mean {z s t : ℝ} (hz : 0 ≤ z) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (f : ℕ × ℕ × ℕ → ℝ) :
    (∫ x, f x ∂four z s t) =
      z*f (0,0,0)+s*f (1,0,0)+s*f (0,1,0)+t*f (0,0,1) := by
  have h : ∀ (u : ℝ) (x : ℕ × ℕ × ℕ), Integrable f (ENNReal.ofReal u • Measure.dirac x) :=
    fun u x => (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  rw [four,integral_add_measure (((h _ _).add_measure (h _ _)).add_measure (h _ _)) (h _ _),
    integral_add_measure ((h _ _).add_measure (h _ _)) (h _ _),
    integral_add_measure (h _ _) (h _ _)]
  simp [integral_smul_measure, ENNReal.toReal_ofReal hz, ENNReal.toReal_ofReal hs,
    ENNReal.toReal_ofReal ht]

theorem four_variance {z s t : ℝ} (hz : 0 ≤ z) (hs : 0 ≤ s) (ht : 0 ≤ t)
    [IsProbabilityMeasure (four z s t)] (f : ℕ × ℕ × ℕ → ℝ) :
    variance f (four z s t) =
      (z*f (0,0,0)^2+s*f (1,0,0)^2+s*f (0,1,0)^2+t*f (0,0,1)^2) -
      (z*f (0,0,0)+s*f (1,0,0)+s*f (0,1,0)+t*f (0,0,1))^2 := by
  rw [variance_eq_sub (four_mem _ _ _ _), four_mean hz hs ht, four_mean hz hs ht]
  rfl

variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

theorem sites_mem (k : ℕ) {f : α → ℝ} (hf : MemLp f 2 μ) :
    MemLp (sumSites k f) 2 (Measure.pi (fun _ : Fin k => μ)) :=
  memLp_finsetSum (f := fun (i : Fin k) (x : Fin k → α) => f (x i)) Finset.univ fun i _ =>
    hf.comp_measurePreserving (measurePreserving_eval _ i)

theorem sites_variance (k : ℕ) {f : α → ℝ} (hf : MemLp f 2 μ) :
    variance (sumSites k f) (Measure.pi (fun _ : Fin k => μ)) = k * variance f μ := by
  have he := variance_sum_pi (μ := fun _ : Fin k => μ) (X := fun _ => f) (fun _ => hf)
  have heq : sumSites k f = ∑ i : Fin k, fun x : Fin k → α => f (x i) := by
    funext x
    simp [sumSites,Finset.sum_apply]
  rw [heq,he]
  simp

theorem sites_mean (k : ℕ) {f : α → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, sumSites k f x ∂Measure.pi (fun _ : Fin k => μ)) = k * ∫ x, f x ∂μ := by
  unfold sumSites
  rw [integral_finsetSum _ (f := fun (i : Fin k) (x : Fin k → α) => f (x i))
      (fun i _ => (hf.comp_measurePreserving (measurePreserving_eval _ i)).integrable (by norm_num))]
  have he : ∀ i : Fin k, (∫ x, f (x i) ∂Measure.pi (fun _ : Fin k => μ)) = ∫ x, f x ∂μ := by
    intro i
    have hp := measurePreserving_eval (fun _ : Fin k => μ) i
    have hu := integral_map hp.aemeasurable (f := f) (by rw [hp.map_eq]; exact hf.aestronglyMeasurable)
    rw [hp.map_eq] at hu
    exact hu.symm
  simp [he]

theorem pair_source_eq (a c : ℝ) (k : ℕ) (π : Measure UnitAddCircle) [IsProbabilityMeasure π] :
    pairSource a c k π =
      (Measure.pi (fun _ : Fin k => source a c k)).map pairCounts := by
  rw [← observed_law a c k π, Measure.map_map (measurable_of_countable _)
    (measurable_observed a c k)]
  rfl

theorem pair_sum_first (k : ℕ) :
    firstCount ∘ (@pairCounts k) = sumSites k (firstCount ∘ offspring) := by
  ext x
  simp [firstCount,pairCounts,aggregate,offspring,sumSites,Finset.sum_add_distrib]

theorem pair_sum_second (k : ℕ) :
    secondCount ∘ (@pairCounts k) = sumSites k (secondCount ∘ offspring) := by
  ext x
  simp [secondCount,pairCounts,aggregate,offspring,sumSites,Finset.sum_add_distrib]

theorem point_sum (k : ℕ) :
    (fun x : Fin k → ℕ × ℕ × ℕ => (points (aggregate x):ℝ)) =
      sumSites k ((firstCount ∘ offspring) + (secondCount ∘ offspring)) := by
  ext x
  simp [firstCount,secondCount,points,aggregate,offspring,sumSites,Finset.sum_add_distrib]

theorem four_stats {z s t : ℝ} (hz : 0 ≤ z) (hs : 0 ≤ s) (ht : 0 ≤ t)
    [IsProbabilityMeasure (four z s t)] :
    variance (firstCount ∘ offspring) (four z s t) = s+t-(s+t)^2 ∧
    variance (secondCount ∘ offspring) (four z s t) = s+t-(s+t)^2 ∧
    variance ((firstCount ∘ offspring)+(secondCount ∘ offspring)) (four z s t) =
      2*s+4*t-(2*s+2*t)^2 := by
  simp only [four_variance hz hs ht]
  norm_num [offspring,firstCount,secondCount]
  ring_nf

/-- Finite-source covariance and total variance. -/
theorem source_moments {a c : ℝ} {k : ℕ} (π : Measure UnitAddCircle) [IsProbabilityMeasure π]
    (ha : 0 < a) (hk : a+|c| ≤ k) :
    covariance firstCount secondCount (pairSource a c k π) = overlap a c - a^2/k ∧
    variance (fun n : ℕ => (n:ℝ)) (pointSource a c k π) = 2*a + 2*overlap a c - 4*a^2/k := by
  obtain ⟨hp,hs,ht,_,hq,_⟩ := rates ha hk
  let z := 1-active a c k
  let s := singleRate a c k
  let t := sharedRate a c k
  have he : source a c k = four z s t := source_four ha hk
  have hprob : IsProbabilityMeasure (four z s t) := he ▸ sourceProbability a c k
  have h₁ := four_mem z s t (firstCount ∘ offspring)
  have h₂ := four_mem z s t (secondCount ∘ offspring)
  have hc := variance_fun_add (sites_mem k h₁) (sites_mem k h₂)
  have ha' : (fun x => sumSites k (firstCount ∘ offspring) x +
      sumSites k (secondCount ∘ offspring) x) =
      sumSites k ((firstCount ∘ offspring)+(secondCount ∘ offspring)) := by
    ext x
    simp [sumSites,Finset.sum_add_distrib]
  obtain ⟨hA,hB,hAB⟩ := four_stats (z:=z) (sub_nonneg.mpr hq) hs ht
  rw [ha',sites_variance k (h₁.add h₂),sites_variance k h₁,sites_variance k h₂,hA,hB,hAB] at hc
  have h₃ : (k:ℝ) * (2*s+4*t-(2*s+2*t)^2) = 2*a+2*overlap a c-4*a^2/k := by
    unfold s t singleRate sharedRate
    field_simp
    ring
  have h₄ : (k:ℝ)*(s+t-(s+t)^2) = a-a^2/k := by
    unfold s t singleRate sharedRate
    field_simp
    ring
  rw [h₃,h₄,mul_div_assoc (4 : ℝ)] at hc
  rw [pair_source_eq,point_source_eq,he,
    covariance_map (measurable_of_countable _).aestronglyMeasurable
      (measurable_of_countable _).aestronglyMeasurable (measurable_of_countable _).aemeasurable,
    variance_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable,
    pair_sum_first,pair_sum_second]
  refine ⟨by linarith,?_⟩
  change variance (fun x : Fin k → ℕ × ℕ × ℕ => (points (aggregate x):ℝ)) _ = _
  rw [point_sum,sites_variance k (h₁.add h₂),hAB,h₃]

end
end
end RareEventsOverview
