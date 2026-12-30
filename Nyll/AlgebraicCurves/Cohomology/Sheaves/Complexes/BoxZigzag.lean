/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.Lattice
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Set
public import Mathlib.Topology.Category.TopCat.Opens
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverOf
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafHom
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafLerayBicomplex
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafLerayDoubleComplex
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverOfKerDSuccLeRangeD

public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.StripResSubEqSum
import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.ResEqSumBoxZigzag
import StacksFrontier.AlgebraicGeometry.Pullback.AffineOpens

/-!
# Producing a cocycle on the strips

On each affine strip choose a primitive of the original cocycle. On an edge
the two endpoint primitives have equal differentials. Their difference
descends, and the Čech complex identity on each chart gives the last equation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicCurves.Cohomology.Sheaves.Proofs
open OModulePresheaf_exists_strip_res_sub_eq_sum_of_box_zigzag_of_le.G2bStripUniqueAux
open OModulePresheaf_exists_res_eq_sum_of_box_zigzag_of_exists_strip_eq_sum.G2aBody
  renaming res_res → composeRestrictions

universe u

namespace AlgebraicGeometry.OModulePresheaf

theorem exists_box_zigzag_of_d_eq_zero_of_isAffineOpen
    {k : Type u} [Field k] {X Y P : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
    [QuasiCompact fX] [IsSeparated fX] [QuasiCompact fY] [IsSeparated fY]
    (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (hP : IsPullback p₁ p₂ fX fY)
    (𝒲 : P.OrderedAffineCover) (𝒱 : Y.OrderedAffineCover)
    (c : (OModulePresheaf.unit (p₁ ≫ fX)).cochain 𝒲 1)
    (hc : (OModulePresheaf.unit (p₁ ≫ fX)).d 𝒲 1 c = 0)
    (U : X.Opens) (hU : IsAffineOpen U) :
    ∃ (γ : ∀ (σ : 𝒱.Idx 0) (t : 𝒲.Idx 0), Γ(P, 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ))
      (e : ∀ σ : 𝒱.Idx 1, Γ(P, p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ)),
      (∀ (σ : 𝒱.Idx 0) (t : 𝒲.Idx (0 + 1)),
        (P.presheaf.map (homOfLE (inf_le_left.trans inf_le_left :
            𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ 𝒲.inter t)).op).hom (c t)
          = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
              (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ)
                (inf_le_inf_right (p₁ ⁻¹ᵁ U) (CechCochains.inter_le_omit 𝒲.U t.val j)))).op).hom
                  (γ σ (𝒲.face t
                  j))) ∧
      (∀ (σ : 𝒱.Idx (0 + 1)) (t : 𝒲.Idx 0),
        (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ) inf_le_right :
            𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ)).op).hom (e σ)
          = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
              (P.presheaf.map (homOfLE (inf_le_inf_left (𝒲.inter t ⊓ p₁ ⁻¹ᵁ U)
                (p₂.preimage_mono (CechCochains.inter_le_omit 𝒱.U σ.val j)))).op).hom
                  (γ (𝒱.face σ j) t)) ∧
      (∀ ρ : 𝒱.Idx (1 + 1),
        ∑ j : Fin (1 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_left (p₁ ⁻¹ᵁ U)
              (p₂.preimage_mono (CechCochains.inter_le_omit 𝒱.U ρ.val j)))).op).hom
                (e (𝒱.face ρ j)) = 0) := by
  change (∀ t : 𝒲.Idx 1, Γ(P, 𝒲.inter t)) at c
  have : IsSeparated p₁ :=
    MorphismProperty.of_isPullback hP.flip (inferInstance : IsSeparated fY)
  let := Scheme.OrderedAffineCoverOf.moduleSections (p₁ ≫ fX)
  have affine {n : ℕ} (s : 𝒱.Idx n) :
      IsAffineOpen (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter s) :=
    IsAffineOpen.inf_preimage_of_isPullback hP (isAffineOpen_top (Spec (.of k))) hU le_top
      (Stacks.Cech.inter_isAffineOpen fY 𝒱.U 𝒱.isAffineOpen s.val) le_top rfl
  let K {n : ℕ} (s : 𝒱.Idx n) := 𝒲.restrict (p₁ ≫ fX) (affine s)
  have box {n m : ℕ} (s : 𝒱.Idx n) (t : 𝒲.Idx m) :
      (K s).inter t = 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter s :=
    (restrict_inter 𝒲 (p₁ ≫ fX) (affine s) t).trans (inf_assoc _ _ _).symm
  have inside {n m : ℕ} (s : 𝒱.Idx n) (t : 𝒲.Idx m) : (K s).inter t ≤ 𝒲.inter t :=
    (box s t).le.trans (inf_le_left.trans inf_le_left)
  let localC {n : ℕ} (s : 𝒱.Idx n) : (K s).cochain 1 := fun t => rr (inside s t) (c t)
  have primitive (s : 𝒱.Idx 0) : ∃ g, (K s).d (p₁ ≫ fX) 0 g = localC s := by
    change localC s ∈ LinearMap.range ((K s).d (p₁ ≫ fX) 0)
    refine Scheme.OrderedAffineCoverOf.ker_d_succ_le_range_d_of_isAffineOpen
      (p₁ ≫ fX) (K s) (affine s) 0 ?_
    rw [LinearMap.mem_ker]
    funext t
    have eq : (unit (p₁ ≫ fX)).d 𝒲 1 c t = 0 := congrFun hc t
    erw [d_apply] at eq
    have restriction := congrArg (rr (inside s t)) eq
    erw [map_sum, map_zero] at restriction
    simp only [Scheme.OrderedAffineCoverOf.d_apply, localC, rr, Pi.zero_apply]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) restriction
    erw [map_zsmul, unit_res_apply (π := p₁ ≫ fX), composeRestrictions, composeRestrictions]
    rfl
  choose g hg using primitive
  let γ (s : 𝒱.Idx 0) (t : 𝒲.Idx 0) := rr (box s t).ge (g s t)
  have hV : ∀ (σ : 𝒱.Idx 0) (t : 𝒲.Idx (0 + 1)),
      rr (inf_le_left.trans inf_le_left) (c t)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            rr (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ) (inf_le_inf_right (p₁ ⁻¹ᵁ U)
              (CechCochains.inter_le_omit 𝒲.U t.val j)))
              (γ σ (𝒲.face t j)) := by
    intro s t
    have eq := congrFun (hg s) t
    erw [Scheme.OrderedAffineCoverOf.d_apply] at eq
    have restriction := congrArg (rr (box s t).ge) eq
    erw [map_sum] at restriction
    simp only [localC, rr, composeRestrictions] at restriction
    refine restriction.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    erw [map_zsmul]
    dsimp only [γ, rr]
    erw [composeRestrictions, composeRestrictions]
    rfl
  have edge (s : 𝒱.Idx 1) {m : ℕ} (t : 𝒲.Idx m) (j : Fin 2) :
      (K s).inter t ≤ 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter (𝒱.face s j) :=
    (box s t).le.trans (inf_le_inf_left _
      (p₂.preimage_mono (CechCochains.inter_le_omit 𝒱.U s.val j)))
  let endpoint (s : 𝒱.Idx 1) (j : Fin 2) : (K s).cochain 0 :=
    fun t => rr (edge s t j) (γ (𝒱.face s j) t)
  have boundary (s : 𝒱.Idx 1) (j : Fin 2) :
      (K s).d (p₁ ≫ fX) 0 (endpoint s j) = localC s := by
    funext t
    have eq := congrArg (rr (edge s t j)) (hV (𝒱.face s j) t)
    erw [map_sum] at eq
    simp only [rr, composeRestrictions] at eq
    simp only [Scheme.OrderedAffineCoverOf.d_apply, endpoint, localC, rr]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) eq.symm
    erw [map_zsmul]
    dsimp only [γ, rr]
    erw [composeRestrictions, composeRestrictions, composeRestrictions, composeRestrictions]
    rfl
  choose e values using fun (s : 𝒱.Idx 1) =>
    (K s).descendDifference (p₁ ≫ fX) (endpoint s 0) (endpoint s 1)
      ((boundary s 0).trans (boundary s 1).symm)
  have hH : ∀ (σ : 𝒱.Idx (0 + 1)) (t : 𝒲.Idx 0),
      rr (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ) inf_le_right :
          𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ) (e σ)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            rr (inf_le_inf_left (𝒲.inter t ⊓ p₁ ⁻¹ᵁ U)
              (p₂.preimage_mono (CechCochains.inter_le_omit 𝒱.U σ.val j))) (γ (𝒱.face σ j) t) := by
    intro s t
    have eq := values s t (box s t).ge
    simp only [endpoint, rr, composeRestrictions] at eq
    rw [Fin.sum_univ_two]
    simp only [rr, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
      neg_smul, ← sub_eq_add_neg]
    exact eq
  refine ⟨γ, e, hV, hH, fun ρ => (K ρ).aug_injective (p₁ ≫ fX) ?_⟩
  erw [map_zero]
  funext t
  erw [Scheme.OrderedAffineCoverOf.aug_apply, Pi.zero_apply]
  let G := Leray.pullOpen p₂ fY (𝒲.inter t ⊓ p₁ ⁻¹ᵁ U)
  let a : G.cochain 𝒱 0 := fun s => γ s t
  have eq : G.d 𝒱 1 (G.d 𝒱 0 a) ρ = 0 :=
    congrFun (CechCochains.ordD_ordD 𝒱.U G.cechAb 0 a) ρ
  rw [d_apply] at eq
  have lifted := congrArg (rr (box ρ t).le) eq
  erw [map_sum, map_zero] at lifted
  erw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) lifted
  erw [map_zsmul, map_zsmul]
  have inc := (box ρ t).le.trans
    (inf_le_inf_left _ (p₂.preimage_mono (CechCochains.inter_le_omit 𝒱.U ρ.val j)))
  have component : rr (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter (𝒱.face ρ j)) inf_le_right :
      𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter (𝒱.face ρ j) ≤
      p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter (𝒱.face ρ j)) (e (𝒱.face ρ j)) =
      G.d 𝒱 0 a (𝒱.face ρ j) := hH _ _
  have restricted := congrArg (rr inc) component
  erw [rr_rr] at restricted
  erw [composeRestrictions]
  congr 1
  exact restricted.trans (rr_rr (box ρ t).le
    (inf_le_inf_left _ (p₂.preimage_mono (CechCochains.inter_le_omit 𝒱.U ρ.val j))) _).symm

end AlgebraicGeometry.OModulePresheaf
