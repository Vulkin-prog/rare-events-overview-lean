module

public import RareEventsOverview.Forcing
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# A comparison with independent signs

The first coordinate is the sign immediately before the proposed start.
The subsequent L signs have to be the opposite of that coordinate.
-/

namespace RareEventsOverview
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
@[expose] public section

/-- Two possible oriented runs, in a sample of L+1 independent bits. -/
def startEvent (L : ℕ) : Set (Bool × (Fin L → Bool)) :=
  {u | ∀ i, u.2 i = !u.1}

theorem independent_start (L : ℕ) :
    uniformOn univ (startEvent L) = ((2:ℝ≥0∞)^L)⁻¹ := by
  let x : Bool × (Fin L → Bool) := (false,fun _ => true)
  let y : Bool × (Fin L → Bool) := (true,fun _ => false)
  have he : startEvent L = {x} ∪ {y} := by
    ext ⟨b,u⟩
    cases b <;> simp [startEvent,x,y,funext_iff]
  have hd : Disjoint ({x} : Set _) {y} := by simp [x,y]
  rw [he,measure_union hd (measurableSet_singleton y),uniformOn_univ,uniformOn_univ]
  simp only [Measure.count_singleton,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,one_div]
  rw [← two_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)),
    ENNReal.mul_inv_cancel_left (by norm_num) (by simp)]

theorem sign_identities {M : Type} [Monoid M] (f : ℕ →* M)
    (hf : ∀ x, f x ^ 2 = 1) (n : ℕ) :
    f 1 = 1 ∧ f (n^2) = 1 ∧ f (2*n) = f 2 * f n := by
  simp only [map_one,map_pow,hf,map_mul,and_self]

end
end RareEventsOverview
