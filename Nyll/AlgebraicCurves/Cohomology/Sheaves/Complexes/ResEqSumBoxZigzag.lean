/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModuleBaseChange
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.Lattice
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.Category.TopCat.Opens
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverOf
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafLerayBicomplex

/-!
# Descending primitives along the second projection

Two degree-zero cochains with the same differential have a difference
coming from a section. We retain the restriction formula on every smaller
open so that we can use the same descent argument in either coordinate.
-/

@[expose] public section

section ProofImplementation

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry.Scheme.OrderedAffineCoverOf

/-- Descend a difference of local primitives and compute all its restrictions. -/
theorem descendDifference {R : Type u} [CommRing R] {P : Scheme.{u}}
    (π : P ⟶ Spec (.of R)) {W : P.Opens} (K : P.OrderedAffineCoverOf W)
    (x y : K.cochain 0) :
    let := moduleSections π
    K.d π 0 x = K.d π 0 y →
      ∃ z : Γ(P, W), ∀ (s : K.Idx 0) {O : P.Opens} (h : O ≤ K.inter s),
        (P.presheaf.map (homOfLE (h.trans (K.inter_le_base s))).op).hom z =
          (P.presheaf.map (homOfLE h).op).hom (x s) -
          (P.presheaf.map (homOfLE h).op).hom (y s) := by
  intro modules eq
  have mem : x - y ∈ LinearMap.range (K.aug π) := by
    rw [← K.ker_d_zero_eq_range_aug π, LinearMap.mem_ker, map_sub, eq, sub_self]
  obtain ⟨z, hz⟩ := mem
  refine ⟨z, fun s {_} h => ?_⟩
  have restriction := congrFun hz s
  rw [K.aug_apply, Pi.sub_apply] at restriction
  rw [← map_sub, ← restriction, ← CommRingCat.comp_apply, ← Functor.map_comp,
    ← op_comp, homOfLE_comp]

end AlgebraicGeometry.Scheme.OrderedAffineCoverOf

namespace AlgebraicCurves.Cohomology.Sheaves.Proofs
namespace OModulePresheaf_exists_res_eq_sum_of_box_zigzag_of_exists_strip_eq_sum

namespace G2aBody

section Res
variable {P : Scheme.{u}}

theorem res_res {U V W : P.Opens} (h₁ : W ≤ V) (h₂ : V ≤ U) (x : Γ(P, U)) :
    (P.presheaf.map (homOfLE h₁).op).hom ((P.presheaf.map (homOfLE h₂).op).hom x)
      = (P.presheaf.map (homOfLE (h₁.trans h₂)).op).hom x := by
  change (P.presheaf.map (homOfLE h₂).op ≫ P.presheaf.map (homOfLE h₁).op).hom x = _
  rw [← Functor.map_comp]
  rfl

end Res

section Cover

variable {k : Type u} [Field k] {X Y P : Scheme.{u}}
  (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
  [IsSeparated fX] [IsSeparated fY]
  (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (hP : IsPullback p₁ p₂ fX fY)
  (𝒲 : P.OrderedAffineCover) (𝒱 : Y.OrderedAffineCover)
  (U : X.Opens) (hU : IsAffineOpen U)

/-- Slice the row cover by the chosen intersection in the first direction. -/
noncomputable def boxCover {n : ℕ} (t : 𝒲.Idx n) :
    P.OrderedAffineCoverOf (𝒲.inter t ⊓ p₁ ⁻¹ᵁ U) := by
  have : IsSeparated p₁ := MorphismProperty.of_isPullback hP.flip inferInstance
  have affine : IsAffineOpen (𝒲.inter t) :=
    Stacks.Cech.inter_isAffineOpen (p₁ ≫ fX) 𝒲.U 𝒲.isAffineOpen t.val
  exact OModulePresheaf.Leray.rowCover p₂ fY 𝒱
    (Scheme.OrderedAffineCover.fiberAffineOpen p₁ fX affine hU)

variable {fX fY p₁ p₂ 𝒲 𝒱 U}

end Cover

end G2aBody

open G2aBody in
theorem
  _root_.AlgebraicGeometry.OModulePresheaf.exists_res_eq_sum_of_box_zigzag_of_exists_strip_eq_sum
    {k : Type u} [Field k] {X Y P : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
    [IsSeparated fX] [IsSeparated fY]
    (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (hP : IsPullback p₁ p₂ fX fY)
    (𝒲 : P.OrderedAffineCover) (𝒱 : Y.OrderedAffineCover)
    (c : (OModulePresheaf.unit (p₁ ≫ fX)).cochain 𝒲 1)
    (U : X.Opens) (hU : IsAffineOpen U)
    (γ : ∀ (σ : 𝒱.Idx 0) (t : 𝒲.Idx 0), Γ(P, 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ))
    (e : ∀ σ : 𝒱.Idx 1, Γ(P, p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ))
    (hV : ∀ (σ : 𝒱.Idx 0) (t : 𝒲.Idx (0 + 1)),
      (P.presheaf.map (homOfLE (inf_le_left.trans inf_le_left :
          𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ 𝒲.inter t)).op).hom (c t)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ)
              (inf_le_inf_right (p₁ ⁻¹ᵁ U)
                (CechCochains.inter_le_omit 𝒲.U t.val j)))).op).hom (γ σ (𝒲.face t
                j)))
    (hH : ∀ (σ : 𝒱.Idx (0 + 1)) (t : 𝒲.Idx 0),
      (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ) inf_le_right :
          𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ)).op).hom (e σ)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_left (𝒲.inter t ⊓ p₁ ⁻¹ᵁ U)
              ((TopologicalSpace.Opens.map p₂.base).monotone
                (CechCochains.inter_le_omit 𝒱.U σ.val j)))).op).hom
                (γ (𝒱.face σ j) t))
    (he : ∃ g : ∀ i : 𝒱.Idx 0, Γ(P, p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter i),
      ∀ σ : 𝒱.Idx (0 + 1), e σ
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_left (p₁ ⁻¹ᵁ U)
              ((TopologicalSpace.Opens.map p₂.base).monotone
                (CechCochains.inter_le_omit 𝒱.U σ.val j)))).op).hom
                (g (𝒱.face σ j))) :
    ∃ β : ∀ t : 𝒲.Idx 0, Γ(P, 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U),
      ∀ t : 𝒲.Idx (0 + 1),
        (P.presheaf.map (homOfLE (inf_le_left : 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ≤ 𝒲.inter t)).op).hom (c t)
          = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
              (P.presheaf.map (homOfLE (inf_le_inf_right (p₁ ⁻¹ᵁ U)
                (CechCochains.inter_le_omit 𝒲.U t.val j))).op).hom (β (𝒲.face t j)) := by
  change (∀ t : 𝒲.Idx 1, Γ(P, 𝒲.inter t)) at c
  obtain ⟨g, primitive⟩ := he
  let K {n : ℕ} (t : 𝒲.Idx n) := boxCover fX fY p₁ p₂ hP 𝒲 𝒱 U hU t
  have box {n m : ℕ} (t : 𝒲.Idx n) (s : 𝒱.Idx m) :
      (K t).inter s = 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter s :=
    OModulePresheaf.Leray.inter_row p₂ 𝒱 (𝒲.inter t ⊓ p₁ ⁻¹ᵁ U) s
  have intoStrip {n m : ℕ} (t : 𝒲.Idx n) (s : 𝒱.Idx m) :
      (K t).inter s ≤ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter s :=
    (box t s).le.trans (inf_le_inf_right _ inf_le_right)
  let x (t : 𝒲.Idx 0) : (K t).cochain 0 := fun s =>
    (P.presheaf.map (homOfLE (box t s).le).op).hom (γ s t)
  let y (t : 𝒲.Idx 0) : (K t).cochain 0 := fun s =>
    (P.presheaf.map (homOfLE (intoStrip t s)).op).hom (g s)
  let := Scheme.OrderedAffineCoverOf.moduleSections (p₁ ≫ fX)
  have same (t : 𝒲.Idx 0) : (K t).d (p₁ ≫ fX) 0 (x t) = (K t).d (p₁ ≫ fX) 0 (y t) := by
    funext s
    change 𝒱.Idx 1 at s
    have left := congrArg (P.presheaf.map (homOfLE (box t s).le).op).hom (hH s t)
    have right := congrArg (P.presheaf.map (homOfLE (intoStrip t s)).op).hom (primitive s)
    erw [map_sum] at left right
    erw [Scheme.OrderedAffineCoverOf.d_apply, Scheme.OrderedAffineCoverOf.d_apply]
    erw [Fin.sum_univ_two] at left right
    simp only [x, y]
    erw [Fin.sum_univ_two, Fin.sum_univ_two]
    erw [map_zsmul, map_zsmul, res_res, res_res] at left right
    erw [res_res] at left
    erw [res_res, res_res, res_res, res_res]
    exact left.symm.trans right
  choose β value using fun (t : 𝒲.Idx 0) => (K t).descendDifference (p₁ ≫ fX) (x t) (y t) (same t)
  refine ⟨β, fun t => (K t).aug_injective (p₁ ≫ fX) ?_⟩
  funext s
  have vert := congrArg (P.presheaf.map (homOfLE (box t s).le).op).hom (hV s t)
  erw [map_sum] at vert
  erw [Scheme.OrderedAffineCoverOf.aug_apply, Scheme.OrderedAffineCoverOf.aug_apply, map_sum]
  simp only [res_res] at vert ⊢
  have faceValue (j : Fin 2) := value (𝒲.face t j) s
    ((box t s).le.trans ((inf_le_inf_right _ (inf_le_inf_right _
      (CechCochains.inter_le_omit 𝒲.U t.val j))).trans (box (𝒲.face t j) s).ge))
  simp only [x, y, res_res] at faceValue
  erw [vert, Fin.sum_univ_two, Fin.sum_univ_two]
  erw [map_zsmul, map_zsmul, map_zsmul, map_zsmul]
  erw [res_res, res_res, res_res, res_res]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, ← sub_eq_add_neg]
  erw [faceValue 0, faceValue 1, sub_sub_sub_cancel_right]
  rfl

end OModulePresheaf_exists_res_eq_sum_of_box_zigzag_of_exists_strip_eq_sum
end AlgebraicCurves.Cohomology.Sheaves.Proofs
end ProofImplementation
