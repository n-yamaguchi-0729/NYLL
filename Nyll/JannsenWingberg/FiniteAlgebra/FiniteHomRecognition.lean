/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Recognition of finite modules from Hom counts

Partitioning linear maps by their image submodules recovers the number of surjections from
Hom counts. This also gives cancellation of a common finite direct summand. The argument is
that of `lem:finite-hom-recognition` in §4 of `padic_AbsoluteGalois_Simplification.tex`.
-/

@[expose] public section

namespace ProCGroups.FiniteAlgebra

universe u v

variable {R : Type u} [Semiring R]
variable {M N B C : Type v}
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid B] [Module R B] [AddCommMonoid C] [Module R C]

private abbrev SurjectiveLinearMap (R : Type u) [Semiring R]
    (A B : Type v) [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B] :=
  {f : A →ₗ[R] B // Function.Surjective f}

private theorem finite_linearMap [Finite M] [Finite B] : Finite (M →ₗ[R] B) :=
  Finite.of_injective (fun f : M →ₗ[R] B => (f : M → B)) DFunLike.coe_injective

private theorem finite_submodule [Finite B] : Finite (Submodule R B) :=
  Finite.of_injective (fun D : Submodule R B => (D : Set B)) SetLike.coe_injective

private noncomputable def linearMapRangeEquiv :
    (Σ D : Submodule R B, SurjectiveLinearMap R M D) ≃ (M →ₗ[R] B) := by
  let includeRange (f : Σ D : Submodule R B, SurjectiveLinearMap R M D) : M →ₗ[R] B :=
    f.1.subtype.comp f.2.val
  have range_includeRange (f : Σ D : Submodule R B, SurjectiveLinearMap R M D) :
      LinearMap.range (includeRange f) = f.1 := by
    change LinearMap.range (f.1.subtype.comp f.2.val) = f.1
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr f.2.property),
      Submodule.range_subtype]
  refine Equiv.ofBijective includeRange ⟨?_, ?_⟩
  · rintro ⟨D, f⟩ ⟨E, g⟩ h
    have hDE : D = E :=
      (range_includeRange ⟨D, f⟩).symm.trans
        ((congrArg LinearMap.range h).trans (range_includeRange ⟨E, g⟩))
    subst E
    have hfg : f = g := by
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact DFunLike.congr_fun h x
    rw [hfg]
  · intro f
    exact ⟨⟨f.range, f.rangeRestrict, f.surjective_rangeRestrict⟩,
      f.subtype_comp_rangeRestrict⟩

private theorem card_surjectiveLinearMap_top :
    Nat.card (SurjectiveLinearMap R M (⊤ : Submodule R B)) =
      Nat.card (SurjectiveLinearMap R M B) := by
  let e : (⊤ : Submodule R B) ≃ₗ[R] B := Submodule.topEquiv
  apply Nat.card_congr
  refine
    { toFun := fun f => ⟨e.toLinearMap.comp f.val, e.surjective.comp f.property⟩
      invFun := fun f => ⟨e.symm.toLinearMap.comp f.val, e.symm.surjective.comp f.property⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro f
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact e.symm_apply_apply (f.val x)
  · intro f
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact e.apply_symm_apply (f.val x)

private theorem card_linearMap_eq_sum [Finite M] [Finite B] [Fintype (Submodule R B)]
    [DecidableEq (Submodule R B)] :
    Nat.card (M →ₗ[R] B) =
      (∑ D ∈ (Finset.univ.erase (⊤ : Submodule R B)),
        Nat.card (SurjectiveLinearMap R M D)) + Nat.card (SurjectiveLinearMap R M B) := by
  let _ (D : Submodule R B) : Finite (M →ₗ[R] D) := finite_linearMap
  rw [Nat.card_congr (linearMapRangeEquiv (R := R) (M := M) (B := B)).symm,
    Nat.card_sigma, ← card_surjectiveLinearMap_top]
  exact (Finset.sum_erase_add Finset.univ (fun D : Submodule R B =>
    Nat.card (SurjectiveLinearMap R M D)) (Finset.mem_univ _)).symm

private theorem card_lt_of_proper [Finite B] {D : Submodule R B} (hD : D ≠ ⊤) :
    Nat.card D < Nat.card B := by
  classical
  by_contra! h
  apply hD
  apply top_unique
  intro x _
  by_contra hx
  exact (not_lt_of_ge h) (Finite.card_subtype_lt hx)

variable [Finite M] [Finite N]

private theorem card_surjectiveLinearMap_eq_of_homCounts
    (h : ∀ (A : Type v) [AddCommMonoid A] [Module R A] [Finite A],
      Nat.card (M →ₗ[R] A) = Nat.card (N →ₗ[R] A))
    (B : Type v) [AddCommMonoid B] [Module R B] [Finite B] :
    Nat.card (SurjectiveLinearMap R M B) = Nat.card (SurjectiveLinearMap R N B) := by
  classical
  induction hB : Nat.card B using Nat.strongRecOn generalizing B with
  | ind k ih =>
    let finiteSubmodules : Finite (Submodule R B) := finite_submodule
    let fintypeSubmodules : Fintype (Submodule R B) := Fintype.ofFinite _
    have hBCounts := h B
    rw [card_linearMap_eq_sum, card_linearMap_eq_sum] at hBCounts
    have hSums :
        ∑ D ∈ (Finset.univ.erase (⊤ : Submodule R B)), Nat.card (SurjectiveLinearMap R M D) =
        ∑ D ∈ (Finset.univ.erase (⊤ : Submodule R B)), Nat.card (SurjectiveLinearMap R N D) := by
      apply Finset.sum_congr rfl
      intro D hD
      have hLt : Nat.card D < k := hB ▸ card_lt_of_proper (Finset.mem_erase.mp hD).1
      exact ih (Nat.card D) hLt D rfl
    rw [hSums] at hBCounts
    exact Nat.add_left_cancel hBCounts

/-- Finite modules with equal Hom cardinalities into every finite module are linearly isomorphic. -/
theorem nonempty_linearEquiv_of_homCounts
    (h : ∀ (A : Type v) [AddCommMonoid A] [Module R A] [Finite A],
      Nat.card (M →ₗ[R] A) = Nat.card (N →ₗ[R] A)) : Nonempty (M ≃ₗ[R] N) := by
  let finiteMM : Finite (M →ₗ[R] M) := finite_linearMap
  let finiteNN : Finite (N →ₗ[R] N) := finite_linearMap
  let idM : SurjectiveLinearMap R M M := ⟨LinearMap.id, Function.surjective_id⟩
  let idN : SurjectiveLinearMap R N N := ⟨LinearMap.id, Function.surjective_id⟩
  have hMN : Nonempty (SurjectiveLinearMap R M N) := by
    apply (Nat.card_pos_iff.mp ?_).1
    rw [card_surjectiveLinearMap_eq_of_homCounts h N]
    exact Nat.card_pos_iff.mpr ⟨⟨idN⟩, inferInstance⟩
  have hNM : Nonempty (SurjectiveLinearMap R N M) := by
    apply (Nat.card_pos_iff.mp ?_).1
    rw [← card_surjectiveLinearMap_eq_of_homCounts h M]
    exact Nat.card_pos_iff.mpr ⟨⟨idM⟩, inferInstance⟩
  obtain ⟨⟨f, hf⟩⟩ := hMN
  obtain ⟨⟨g, hg⟩⟩ := hNM
  exact ⟨LinearEquiv.ofBijective f (hf.bijective_of_nat_card_le
    (Nat.card_le_card_of_surjective g hg))⟩

/-- A finite common direct summand cancels from a linear isomorphism. -/
theorem nonempty_linearEquiv_of_prod [Finite C] (e : (M × C) ≃ₗ[R] (N × C)) :
    Nonempty (M ≃ₗ[R] N) := by
  apply nonempty_linearEquiv_of_homCounts
  intro A _ _ _
  let finiteCA : Finite (C →ₗ[R] A) := finite_linearMap
  have h : Nat.card ((M × C) →ₗ[R] A) = Nat.card ((N × C) →ₗ[R] A) :=
    Nat.card_congr (LinearEquiv.arrowCongrAddEquiv e (LinearEquiv.refl R A)).toEquiv
  rw [Nat.card_congr (LinearMap.coprodEquiv ℕ).symm.toEquiv,
    Nat.card_congr (LinearMap.coprodEquiv ℕ).symm.toEquiv, Nat.card_prod, Nat.card_prod] at h
  exact Nat.mul_right_cancel (Nat.card_pos (α := C →ₗ[R] A)) h

end ProCGroups.FiniteAlgebra
