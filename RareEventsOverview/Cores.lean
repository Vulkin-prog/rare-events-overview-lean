module

public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Associated

/-!
# Exceptional factors and regular cores

The exceptional factor is defined by a finite product over the prime divisors.
The uniqueness argument uses divisibility and does not require the factors
to be squarefree.
-/

namespace RareEventsOverview
@[expose] public section

/-- Exceptional factor, retaining all powers. -/
def exceptional (e : Finset ℕ) (n : ℕ) :=
  ∏ p ∈ n.primeFactors with p ∈ e, p ^ n.factorization p

/-- Regular core. -/
def core (e : Finset ℕ) (n : ℕ) :=
  ∏ p ∈ n.primeFactors with p ∉ e, p ^ n.factorization p

/-- Description of a decomposition into an exceptional and a regular part. -/
def isSplit (e : Finset ℕ) (n s d : ℕ) : Prop :=
  n = s*d ∧ (∀ p : ℕ, p.Prime → p ∣ s → p ∈ e) ∧ Nat.Coprime d (∏ p ∈ e, p)

theorem split_exists (e : Finset ℕ) (he : ∀ p ∈ e, Nat.Prime p) {n : ℕ} (hn : 0 < n) :
    isSplit e n (exceptional e n) (core e n) := by
  refine ⟨?_,?_,?_⟩
  · rw [exceptional,core,Finset.prod_filter_mul_prod_filter_not]
    exact Nat.prod_primeFactors_pow_factorization hn.ne'
  · intro p hp h
    obtain ⟨q,hq,hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hq
    have eq := (Nat.prime_dvd_prime_iff_eq hp (Nat.mem_primeFactors.mp h₁).1).mp
      (hp.dvd_of_dvd_pow hd)
    exact eq.symm ▸ h₂
  rw [Nat.coprime_prod_right_iff]
  intro p h
  have hp := he p h
  apply Nat.Coprime.symm
  rw [hp.coprime_iff_not_dvd]
  intro hd
  obtain ⟨q,hq,hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hq
  have eq := (Nat.prime_dvd_prime_iff_eq hp (Nat.mem_primeFactors.mp h₁).1).mp
    (hp.dvd_of_dvd_pow hdiv)
  exact h₂ (eq ▸ h)

theorem split_cross {e : Finset ℕ} {n s d s' d' : ℕ}
    (h : isSplit e n s d) (h' : isSplit e n s' d') : s ∣ s' := by
  have hc : s.Coprime d' := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hd
    exact hp.coprime_iff_not_dvd.mp
      ((Nat.coprime_prod_right_iff.mp h'.2.2 p (h.2.1 p hp hd)).symm)
  exact hc.dvd_of_dvd_mul_right (by rw [← h'.1,h.1]; exact dvd_mul_right _ _)

theorem split_unique {e : Finset ℕ} {n s d s' d' : ℕ} (hn : 0 < n)
    (h : isSplit e n s d) (h' : isSplit e n s' d') : s = s' ∧ d = d' := by
  have eq := Nat.dvd_antisymm (split_cross h h') (split_cross h' h)
  subst s'
  have hs : s ≠ 0 := by
    intro he
    exact hn.ne' (by rw [h.1,he,zero_mul])
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hs) (h.1.symm.trans h'.1)⟩

theorem descendant_value {M : Type} [CommMonoid M] (f : ℕ →* M)
    {e : Finset ℕ} (ξ : ℕ → M) (hξ : ∀ p ∈ e, f p = ξ p)
    {n s d : ℕ} (hn : 0 < n) (h : isSplit e n s d) :
    f n = (∏ p ∈ s.primeFactors, ξ p ^ s.factorization p) * f d := by
  have hs : s ≠ 0 := by
    intro he
    exact hn.ne' (by rw [h.1,he,zero_mul])
  rw [h.1,map_mul]
  congr 1
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hs,map_prod]
  refine Finset.prod_congr rfl fun p hp => ?_
  obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp hp
  rw [map_pow,hξ p (h.2.1 p h₁ h₂)]

end
end RareEventsOverview
