module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Weighted binary relations

The translation of a nonempty fibre is adapted from Brice Pouly's
PaperC/Affine/System.lean, commit b9fa9ba490f201b408a302a86f1594ee620b228b
of Vulkin-prog/paper-c-lean (Apache-2.0). This version uses Nat.card and
the dual map to express the error through the space of relations.
-/

namespace RareEventsOverview
open Module

noncomputable section
@[expose] public section

variable {V W : Type} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W]

/-- Probability of the affine constraints under a uniform input. -/
def affineProbability (A : V →ₗ[ZMod 2] W) (b : W) : ℝ :=
  (Nat.card {x : V // A x = b} : ℝ) / Nat.card V

/-- Dimension of the space of relations among the rows. -/
def relations (A : V →ₗ[ZMod 2] W) := finrank (ZMod 2) A.dualMap.ker

/-- Compatibility factor, equal to one on the image and zero elsewhere. -/
def compatible (A : V →ₗ[ZMod 2] W) (b : W) : ℝ := by
  classical
  exact if b ∈ A.range then 1 else 0

theorem fiber_card (A : V →ₗ[ZMod 2] W) (b : W) (h : b ∈ A.range) :
    Nat.card {x : V // A x = b} = Nat.card A.ker := by
  obtain ⟨x₀,rfl⟩ := h
  exact Nat.card_congr
    { toFun := fun x => ⟨x.1 - x₀, by rw [LinearMap.mem_ker, map_sub, x.2, sub_self]⟩
      invFun := fun k => ⟨k.1 + x₀, by rw [map_add, k.2, zero_add]⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun k => Subtype.ext (add_sub_cancel_right _ _) }

theorem binary_card (V : Type) [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] : Nat.card V = 2 ^ finrank (ZMod 2) V := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_eq_fintype_card (α := ZMod 2),
    ZMod.card]

variable [FiniteDimensional (ZMod 2) V] [FiniteDimensional (ZMod 2) W]

omit [FiniteDimensional (ZMod 2) V] in
theorem relation_rank (A : V →ₗ[ZMod 2] W) :
    finrank (ZMod 2) A.range + relations A = finrank (ZMod 2) W := by
  have h := A.dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range,Subspace.dual_finrank_eq] at h
  exact h

/-- Equation (3.1) for any number of rows. This includes inconsistent systems. -/
theorem weighted_relations (A : V →ₗ[ZMod 2] W) (b : W) :
    affineProbability A b = (2:ℝ)^relations A / 2^finrank (ZMod 2) W * compatible A b ∧
    |affineProbability A b - 1/2^finrank (ZMod 2) W| ≤
      ((2:ℝ)^relations A - 1) / 2^finrank (ZMod 2) W := by
  classical
  have hr := relation_rank A
  by_cases hb : b ∈ A.range
  · have he : affineProbability A b = (2:ℝ)^relations A / 2^finrank (ZMod 2) W := by
      rw [affineProbability,fiber_card A b hb,binary_card A.ker,binary_card V,
        ← A.finrank_range_add_finrank_ker,← hr,pow_add,pow_add]
      push_cast
      field_simp
    rw [he,compatible,ite_eq_left hb,mul_one,← sub_div]
    exact ⟨rfl,le_of_eq (abs_of_nonneg (div_nonneg (sub_nonneg.mpr
      (one_le_pow₀ (by norm_num))) (by positivity)))⟩
  · have hrp : 0 < relations A := by
      by_contra! h
      have he := Submodule.eq_top_of_finrank_eq (S := A.range) (by omega)
      exact hb (he.symm ▸ (Submodule.mem_top : b ∈ (⊤ : Submodule (ZMod 2) W)))
    have hh : IsEmpty {x : V // A x = b} := ⟨fun x => hb ⟨x.1,x.2⟩⟩
    have hu : affineProbability A b = 0 := by simp [affineProbability]
    rw [hu,compatible,ite_eq_right hb,mul_zero,zero_sub,abs_neg,abs_of_pos (by positivity)]
    have hl : (2:ℝ) ≤ 2^relations A := by
      simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hrp)
    exact ⟨rfl,div_le_div_of_nonneg_right (by linarith) (by positivity)⟩

end
end
end RareEventsOverview
