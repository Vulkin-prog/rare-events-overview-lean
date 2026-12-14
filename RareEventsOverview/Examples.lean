module

public import RareEventsOverview.Forcing
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.NormNum

/-!
# Finite checks in the arithmetic and record examples
-/

namespace RareEventsOverview
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

@[expose] public section

/-- Fair sign bits at the relevant primes in increasing order
2, 3, 11, 17, 23, 67, 101. The squares from 5 in 100 cancel. -/
abbrev WindowBits := Bool × Bool × Bool × Bool × Bool × Bool × Bool

/-- A left-maximal run of three signs at 100, encoded on 99, 100, 101, 102. -/
def win100 (x : WindowBits) : Bool :=
  let (p2,p3,p11,p17,_,_,p101) := x
  (p11 != false) && (false == p101) && (p101 == (p2 ^^ p3 ^^ p17))

/-- The analogous test at 67, encoded on 66, 67, 68, 69. -/
def win67 (x : WindowBits) : Bool :=
  let (p2,p3,p11,p17,p23,p67,_) := x
  ((p2 ^^ p3 ^^ p11) != p67) && (p67 == p17) && (p17 == (p3 ^^ p23))

theorem factorizations :
    99 = 3^2*11 ∧ 100 = 2^2*5^2 ∧ 102 = 2*3*17 ∧
    66 = 2*3*11 ∧ 68 = 2^2*17 ∧ 69 = 3*23 ∧
    99*102*66*68 = 6732^2 := by decide

/-- Four of the 128 assignments satisfy both runs, giving the factor of two. -/
theorem window_counts :
    Fintype.card WindowBits = 128 ∧
    (Finset.univ.filter fun x => win100 x).card = 16 ∧
    (Finset.univ.filter fun x => win67 x).card = 16 ∧
    (Finset.univ.filter fun x => win100 x && win67 x).card = 4 := by
  decide +kernel

/-- Every window with at least two candidates contributes at least one pair. -/
theorem energy_count {α : Type} (s : Finset α) (n : α → ℕ) :
    (s.filter fun i => 2 ≤ n i).card ≤ ∑ i ∈ s, (n i).choose 2 := by
  have he : (∑ i ∈ s, if 2 ≤ n i then (1:ℕ) else 0) = (s.filter fun i => 2 ≤ n i).card := by simp
  rw [← he]
  exact Finset.sum_le_sum fun i _ => by
    split
    · exact Nat.choose_pos (by assumption)
    · exact Nat.zero_le _

/-- The left boundary condition depends only on prime signs. -/
theorem initial_block {M : Type} [Monoid M] (f : ℕ →* M) (L : ℕ) :
    (∀ n, 0 < n → n ≤ L → f n = 1) ↔ (∀ p ∈ Nat.primesLE L, f p = 1) := by
  constructor
  · intro h p hp
    obtain ⟨hl,hh⟩ := Nat.mem_primesLE.mp hp
    exact h p hh.pos hl
  · intro h n hn hl
    have hz := Nat.prod_primeFactorsList hn.ne'
    calc
      f n = f n.primeFactorsList.prod := congrArg f hz.symm
      _ = 1 := by
        rw [map_list_prod]
        apply List.prod_eq_one
        intro x hx
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
        exact h p (Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactorsList hp).trans hl,
          Nat.prime_of_mem_primeFactorsList hp⟩)

/-- The all-positive prime assignment has the boundary probability in (3.5). -/
theorem initial_mass (L : ℕ) :
    uniformOn univ {(0 : (Nat.primesLE L) → ZMod 2)} = ((2:ℝ≥0∞)^Nat.primeCounting L)⁻¹ := by
  simp [uniformOn_univ,ZMod.card,Nat.primesLE_card_eq_primeCounting]

/-- Retain strict records only, beginning with historical maximum h. -/
def recordList (h : ℕ) : List ℕ → List ℕ
  | [] => []
  | q :: qs => if h < q then q :: recordList q qs else recordList h qs

/-- Length visible by the physical prefix m. -/
def visible (a q m : ℕ) := min q (m+1-a)

/-- A historical maximum is first exceeded at the (h+1)st visible symbol. -/
theorem recognition (a q h m : ℕ) :
    h < visible a q m ↔ h < q ∧ a+h ≤ m := by
  unfold visible
  omega

theorem record_example :
    recordList 0 [4,2,7,7,11] = [4,7,11] ∧
    (∀ a, visible a 11 (a+7) = 8 ∧ visible a 11 (a+10) = 11) := by
  constructor
  · decide
  · intro a
    unfold visible
    omega

end
end RareEventsOverview
