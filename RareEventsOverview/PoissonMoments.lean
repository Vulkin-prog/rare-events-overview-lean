module

public import RareEventsOverview.SourceMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Poisson moments and the joint probability generating function
-/

namespace RareEventsOverview
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable section
public section

theorem poisson_first_sum (r : ℝ≥0) :
    HasSum (fun n : ℕ => Real.exp (-r) * (r:ℝ)^n / n.factorial * n) (r:ℝ) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one,Nat.cast_zero,mul_zero,sub_zero]
  have h := (hasSum_one_poissonMeasure r).mul_left (r:ℝ)
  rw [mul_one] at h
  convert h using 1
  funext n
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  field_simp

theorem poisson_second_sum (r : ℝ≥0) :
    HasSum (fun n : ℕ => Real.exp (-r) * (r:ℝ)^n / n.factorial * (n:ℝ)^2)
      ((r:ℝ)+(r:ℝ)^2) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero]
  have h := ((hasSum_one_poissonMeasure r).add (poisson_first_sum r)).mul_left (r:ℝ)
  rw [show (r:ℝ)*(1+(r:ℝ)) = (r:ℝ)+(r:ℝ)^2 by ring] at h
  convert h using 1
  funext n
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  field_simp
  ring

theorem poisson_mem (r : ℝ≥0) : MemLp (fun n : ℕ => (n:ℝ)) 2 (poissonMeasure r) := by
  rw [memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable,
    integrable_poissonMeasure_iff]
  simpa only [Real.norm_eq_abs,abs_pow, Nat.abs_cast] using (poisson_second_sum r).summable

theorem poisson_mean (r : ℝ≥0) :
    (∫ n, (n:ℝ) ∂poissonMeasure r) = r := by
  rw [integral_poissonMeasure]
  exact (poisson_first_sum r).tsum_eq

theorem poisson_variance (r : ℝ≥0) :
    variance (fun n : ℕ => (n:ℝ)) (poissonMeasure r) = r := by
  rw [variance_eq_sub (poisson_mem r),poisson_mean]
  change (∫ n, (n:ℝ)^2 ∂poissonMeasure r) - (r:ℝ)^2 = r
  rw [integral_poissonMeasure]
  simp only [smul_eq_mul, (poisson_second_sum r).tsum_eq,add_sub_cancel_right]

theorem poisson_pgf (r : ℝ≥0) (z : ℝ) :
    (∫ n, z^n ∂poissonMeasure r) = Real.exp (r*(z-1)) := by
  rw [integral_poissonMeasure]
  simp only [smul_eq_mul]
  have h := (NormedSpace.expSeries_div_hasSum_exp ((r:ℝ)*z)).mul_left (Real.exp (-r))
  rw [← Real.exp_eq_exp_ℝ,← Real.exp_add,show -(r:ℝ)+r*z = r*(z-1) by ring] at h
  rw [← h.tsum_eq]
  apply tsum_congr
  intro n
  rw [mul_pow]
  ring

/-- Bivariate probability generating function, valid at every real pair. -/
theorem joint_pgf {a : ℝ} (ha : 0 ≤ a) (c u v : ℝ) :
    (∫ x, u^x.1 * v^x.2 ∂pairLimit a c) =
      Real.exp ((a-overlap a c)*(u-1)+(a-overlap a c)*(v-1)+overlap a c*(u*v-1)) := by
  obtain ⟨hb,hle,_⟩ := overlap_bounds ha c
  rw [pairLimit, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable,combined,triple]
  have he : (fun x : ℕ × ℕ × ℕ => u^(offspring x).1 * v^(offspring x).2) =
      (fun x => u^x.1 * (v^x.2.1 * (u*v)^x.2.2)) := by
    funext x
    simp only [offspring,pow_add,mul_pow]
    ring
  rw [he, integral_prod_mul (fun n : ℕ => u^n) (fun x : ℕ × ℕ => v^x.1 * (u*v)^x.2),
    integral_prod_mul (fun n : ℕ => v^n) (fun n : ℕ => (u*v)^n),
    poisson_pgf,poisson_pgf,poisson_pgf,Real.coe_toNNReal _ (sub_nonneg.mpr hle),
    Real.coe_toNNReal _ hb, ← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem hermite_variance {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    variance (fun n : ℕ => (n:ℝ)) (hermite s t) = s+4*t := by
  rw [hermite,variance_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aemeasurable]
  have he : ((fun n : ℕ => (n:ℝ)) ∘ (fun x : ℕ × ℕ => x.1 + 2*x.2)) =
      (fun x => (x.1:ℝ) + 2*(x.2:ℝ)) := by ext; simp
  rw [he,variance_add_prod (poisson_mem _) ((poisson_mem _).const_mul 2),
    variance_const_mul,poisson_variance,poisson_variance,Real.coe_toNNReal _ hs,
    Real.coe_toNNReal _ ht]
  norm_num

theorem limit_variance {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    variance (fun n : ℕ => (n:ℝ)) (pointLimit a c) = 2*a + 2*overlap a c := by
  obtain ⟨hb,hle,_⟩ := overlap_bounds ha c
  rw [hermite_law ha, hermite_variance (by linarith) hb]
  ring

theorem marginal_stats {f : ℕ × ℕ → ℕ} {μ : Measure (ℕ × ℕ)}
    {r : ℝ≥0} (he : μ.map f = poissonMeasure r) :
    MemLp (fun x => (f x:ℝ)) 2 μ ∧ (∫ x, (f x:ℝ) ∂μ) = r ∧
    variance (fun x => (f x:ℝ)) μ = r := by
  let g : ℕ → ℝ := fun n => n
  have hm : AEMeasurable f μ := (measurable_of_countable _).aemeasurable
  have hg : AEStronglyMeasurable g (μ.map f) := (measurable_of_countable _).aestronglyMeasurable
  have hv := variance_map hg.aemeasurable hm
  have hi := integral_map hm hg
  have hl := memLp_map_measure_iff (p := 2) hg hm
  rw [he] at hv hi hl
  exact ⟨hl.mp (poisson_mem _),hi.symm.trans (poisson_mean _),hv.symm.trans (poisson_variance _)⟩

theorem pair_stats {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    (∫ x, firstCount x + secondCount x ∂pairLimit a c) = 2*a ∧
    covariance firstCount secondCount (pairLimit a c) = overlap a c := by
  obtain ⟨hi,hj⟩ := marginal_laws ha c
  obtain ⟨hx,ex,vx⟩ := marginal_stats hi
  obtain ⟨hy,ey,vy⟩ := marginal_stats hj
  rw [Real.coe_toNNReal _ ha] at ex ey vx vy
  constructor
  · unfold firstCount secondCount
    rw [integral_add (hx.integrable (by norm_num)) (hy.integrable (by norm_num)),ex,ey]
    ring
  · have h := variance_fun_add hx hy
    rw [vx,vy] at h
    have hu := limit_variance ha c
    rw [pointLimit,variance_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aemeasurable] at hu
    have he : ((fun n : ℕ => (n:ℝ)) ∘ points) =
        (fun x => firstCount (offspring x) + secondCount (offspring x)) := by
      ext
      simp [firstCount,secondCount,points]
    rw [he] at hu
    have hh : variance (fun x => firstCount x + secondCount x) (pairLimit a c) =
        2*a + 2*overlap a c := by
      rw [pairLimit,variance_map (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aemeasurable]
      exact hu
    change variance (fun x => firstCount x + secondCount x) (pairLimit a c) =
      a + 2*covariance firstCount secondCount (pairLimit a c) + a at h
    linarith

end
end
end RareEventsOverview
