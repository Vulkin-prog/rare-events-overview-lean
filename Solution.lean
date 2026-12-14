module

public import RareEventsOverview

/-! # Proofs of the advertised statements -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section

namespace RareEventsOverview
@[expose] public section
variable {α : Type} [MeasurableSpace α]

/-- The four category probabilities of the two arcs. -/
theorem Results.source_table {a c : ℝ} {k : ℕ} (ha : 0 < a) (hk : a+|c| ≤ k) :
    (source a c k).real {(0,0,0)} = 1-active a c k ∧
    (source a c k).real {(1,0,0)} = singleRate a c k ∧
    (source a c k).real {(0,1,0)} = singleRate a c k ∧
    (source a c k).real {(0,0,1)} = sharedRate a c k :=
  RareEventsOverview.source_table ha hk

/-- The shared random shift is independent of the full array. -/
theorem Results.observed_joint_law (a c : ℝ) (k : ℕ) (π : Measure UnitAddCircle) :
    (π.prod (uniformArray k)).map (fun u => (u.1,observed a c k u)) =
      π.prod (Measure.pi (fun _ : Fin k => source a c k)) :=
  RareEventsOverview.observed_joint_law a c k π

/-- Exact variation of the three arrival counts at one site. -/
theorem Results.one_distance {a c : ℝ} {k : ℕ} (ha : 0 < a) (hk : a+|c| ≤ k) :
    variation (source a c k) (target a c k) = loss (active a c k) :=
  RareEventsOverview.one_distance ha hk

/-- Every measurable readout enjoys the product bound, even if it depends on H. -/
theorem Results.joint_readout {β : Type} [MeasurableSpace β] {a c : ℝ} {k : ℕ}
    (π : Measure UnitAddCircle) [IsProbabilityMeasure π] (ha : 0 < a) (hk : a+|c| ≤ k)
    {f : UnitAddCircle × (Fin k → ℕ × ℕ × ℕ) → β} (hf : Measurable f) :
    variation ((π.prod (uniformArray k)).map (fun u => f (u.1,observed a c k u)))
      ((π.prod (Measure.pi (fun _ : Fin k => target a c k))).map f) ≤ errorBound a c k :=
  RareEventsOverview.joint_readout π ha hk hf

/-- Proposition 2.1 with the larger parameter range and the product bound. -/
theorem Results.grid_comparison {a c : ℝ} {k : ℕ} (π : Measure UnitAddCircle) [IsProbabilityMeasure π]
    (ha : 0 < a) (hk : a+|c| ≤ k) :
    variation (gridSource a c k π) (gridTarget a c k) ≤ errorBound a c k ∧
    variation (gridJoint a c k π) (π.prod (gridTarget a c k)) ≤ errorBound a c k ∧
    errorBound a c k ≤ (2*a-overlap a c)^2/k :=
  RareEventsOverview.grid_comparison π ha hk

/-- The same comparison for the pair of band totals and for their sum. -/
theorem Results.counts_comparison {a c : ℝ} {k : ℕ}
    (π : Measure UnitAddCircle) [IsProbabilityMeasure π] (ha : 0 < a) (hk : a+|c| ≤ k) :
    variation (pairSource a c k π) (pairLimit a c) ≤ errorBound a c k ∧
    variation (pointSource a c k π) (pointLimit a c) ≤ errorBound a c k :=
  RareEventsOverview.counts_comparison π ha hk

/-- The joint and total count laws converge in variation. -/
theorem Results.count_convergence {a : ℝ} (ha : 0 < a) (c : ℝ)
    (π : Measure UnitAddCircle) [IsProbabilityMeasure π] :
    Tendsto (fun k => variation (pairSource a c k π) (pairLimit a c)) atTop (𝓝 0) ∧
    Tendsto (fun k => variation (pointSource a c k π) (pointLimit a c)) atTop (𝓝 0) :=
  RareEventsOverview.count_convergence ha c π

/-- Each marginal of the limiting pair is Poisson. -/
theorem Results.marginal_laws {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    (pairLimit a c).map Prod.fst = poissonMeasure a.toNNReal ∧
    (pairLimit a c).map Prod.snd = poissonMeasure a.toNNReal :=
  RareEventsOverview.marginal_laws ha c

/-- The full point count has a Hermite limit. -/
theorem Results.hermite_law {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    pointLimit a c = hermite (2*a - 2*overlap a c) (overlap a c) :=
  RareEventsOverview.hermite_law ha c

/-- Additional cost of removing the sharing while keeping point intensity. -/
theorem Results.independent_bound {a c : ℝ} {k : ℕ}
    (π : Measure UnitAddCircle) [IsProbabilityMeasure π] (ha : 0 < a) (hk : a+|c| ≤ k) :
    variation (gridSource a c k π) (independentGrid a k) ≤
      errorBound a c k + (1 - Real.exp (-2*overlap a c)) :=
  RareEventsOverview.independent_bound π ha hk

/-- The expected numbers of arrivals and of occupied sites are different. -/
theorem Results.target_occupancy {a c : ℝ} {k : ℕ} (ha : 0 < a) (hk : a+|c| ≤ k) :
    (∫ x, (arrivals (aggregate x):ℝ) ∂Measure.pi (fun _ : Fin k => target a c k)) =
      2*a-overlap a c ∧
    (∫ x, sumSites k occupied x ∂Measure.pi (fun _ : Fin k => target a c k)) =
      k * (1-Real.exp (-active a c k)) ∧
    (k:ℝ) * (1-Real.exp (-active a c k)) < 2*a-overlap a c :=
  RareEventsOverview.target_occupancy ha hk

/-- Exact void probability at finite k. -/
theorem Results.source_void {a c : ℝ} {k : ℕ} (π : Measure UnitAddCircle)
    [IsProbabilityMeasure π] (ha : 0 < a) (hk : a+|c| ≤ k) :
    (pointSource a c k π).real {0} = (1 - active a c k)^k :=
  RareEventsOverview.source_void π ha hk

/-- The distance to a fixed reference measure has a limit. -/
theorem Results.reference_convergence {a : ℝ} (ha : 0 < a) (c : ℝ)
    (π : Measure UnitAddCircle) [IsProbabilityMeasure π] (ν : Measure ℕ) :
    Tendsto (fun k => variation (pointSource a c k π) ν) atTop
      (𝓝 (variation (pointLimit a c) ν)) :=
  RareEventsOverview.reference_convergence ha c π ν

/-- The void event detects a positive gap when there is sharing. -/
theorem Results.wrong_reference {a : ℝ} (ha : 0 < a) (c : ℝ)
    (π : Measure UnitAddCircle) [IsProbabilityMeasure π] :
    Real.exp (-2*a)*(Real.exp (overlap a c)-1) ≤
      liminf (fun k => variation (pointSource a c k π) (poissonMeasure (2*a).toNNReal)) atTop :=
  RareEventsOverview.wrong_reference ha c π

/-- Exact effect of relocating the second band in the original model. -/
theorem Results.moved_source_distance {a c : ℝ} {k : ℕ} (π : Measure UnitAddCircle)
    [IsProbabilityMeasure π] (ha : 0 < a) (hk : a+|c| ≤ k) :
    variation (gridSource a c k π) (movedSource a c k π) = 1 - (1-a/k)^k :=
  RareEventsOverview.moved_source_distance π ha hk

/-- The same effect under Poissonization. -/
theorem Results.moved_target_distance {a c : ℝ} {k : ℕ} (ha : 0 < a) (hk : a+|c| ≤ k) :
    variation (gridTarget a c k) (movedTarget a c k) = 1 - Real.exp (-a) :=
  RareEventsOverview.moved_target_distance ha hk

end
end RareEventsOverview
end
