/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.AlgebraicGeometry.AffineScheme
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

import StacksFrontier.AlgebraicGeometry.Pullback.AffineOpens
import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.ResEqSumBoxZigzag

/-!
# Compatibility of the descended class under restriction

Over a smaller affine rectangle the two primitives have identical vertical
differentials. Descend their difference and evaluate it on the faces of
a horizontal edge.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Sheaves.Proofs
namespace OModulePresheaf_exists_strip_res_sub_eq_sum_of_box_zigzag_of_le

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace G2bStripUniqueAux

variable {P : Scheme.{u}}

/-- Restrict regular functions along an inclusion of open subsets. -/
noncomputable abbrev rr {O O' : P.Opens} (h : O ≤ O') : Γ(P, O') →+* Γ(P, O) :=
  (P.presheaf.map (homOfLE h).op).hom

theorem rr_rr {O O' O'' : P.Opens} (h : O ≤ O') (h' : O' ≤ O'') (x : Γ(P, O'')) :
    rr h (rr h' x) = rr (h.trans h') x := by
  unfold rr
  rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]

private theorem sections_ext {R : Type u} [CommRing R] (π : P ⟶ Spec (.of R))
    {W : P.Opens} (K : P.OrderedAffineCoverOf W) (x y : Γ(P, W))
    (h : ∀ t : K.Idx 0, rr (K.inter_le_base t) x = rr (K.inter_le_base t) y) : x = y :=
  K.aug_injective π (funext h)

private theorem mapAlternating {O W : P.Opens} (h : O ≤ W)
    {V : Fin 2 → P.Opens} (inc : ∀ j, W ≤ V j) (f : ∀ j, Γ(P, V j)) :
    rr h (∑ j : Fin 2, ((-1 : ℤ) ^ j.val) • rr (inc j) (f j)) =
      ∑ j : Fin 2, ((-1 : ℤ) ^ j.val) • rr (h.trans (inc j)) (f j) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, rr_rr]

private theorem horizontal {O A B C D : P.Opens} (ha : O ≤ A) (hb : O ≤ B)
    (ca : A ≤ C) (db : B ≤ D) (dc : D ≤ C) (od : O ≤ D)
    {U V W : Fin 2 → P.Opens} (a : ∀ j, A ≤ U j) (b : ∀ j, B ≤ V j) (d : ∀ j, D ≤ W j)
    (x : Γ(P, C)) (y : Γ(P, D))
    (u : ∀ j, Γ(P, U j)) (v : ∀ j, Γ(P, V j)) (w : ∀ j, Γ(P, W j))
    (left : rr ca x = ∑ j : Fin 2, ((-1 : ℤ) ^ j.val) • rr (a j) (u j))
    (right : rr db y = ∑ j : Fin 2, ((-1 : ℤ) ^ j.val) • rr (b j) (v j))
    (eval : ∀ j, rr (od.trans (d j)) (w j) =
      rr (ha.trans (a j)) (u j) - rr (hb.trans (b j)) (v j)) :
    rr od (rr dc x - y) = rr od (∑ j : Fin 2, ((-1 : ℤ) ^ j.val) • rr (d j) (w j)) := by
  have l := congrArg (rr ha) left
  have r := congrArg (rr hb) right
  rw [rr_rr, mapAlternating] at l r
  rw [map_sub, rr_rr, l, r, ← Finset.sum_sub_distrib, mapAlternating]
  exact Finset.sum_congr rfl fun j _ => by rw [eval, smul_sub]

section Main

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
  (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
  [IsSeparated fX] [IsSeparated fY]
  (p₁ : P ⟶ X) (p₂ : P ⟶ Y)
  (𝒲 : P.OrderedAffineCover) (𝒱 : Y.OrderedAffineCover) (U : X.Opens)

theorem restrict_inter {R : Type u} [CommRing R] (π : P ⟶ Spec (.of R)) [IsSeparated π]
    {W : P.Opens} (hW : IsAffineOpen W) {b : ℕ} (t : (𝒲.restrict π hW).Idx b) :
    (𝒲.restrict π hW).inter t = 𝒲.inter t ⊓ W := by
  change (⨅ j, 𝒲.U (t.val j) ⊓ W) = (⨅ j, 𝒲.U (t.val j)) ⊓ W
  rw [inf_comm (⨅ j, 𝒲.U (t.val j)) W, inf_iInf]
  exact iInf_congr fun _ => inf_comm _ _

end Main

end G2bStripUniqueAux

open OModulePresheaf_exists_res_eq_sum_of_box_zigzag_of_exists_strip_eq_sum.G2aBody in
open G2bStripUniqueAux in
private theorem verticalDifference
    {k : Type u} [Field k] {X Y P : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k))
    [IsSeparated fX]
    (p₁ : P ⟶ X) (p₂ : P ⟶ Y)
    (𝒲 : P.OrderedAffineCover) (𝒱 : Y.OrderedAffineCover)
    (c : (OModulePresheaf.unit (p₁ ≫ fX)).cochain 𝒲 1)
    (U : X.Opens)
    (γ : ∀ (σ : 𝒱.Idx 0) (t : 𝒲.Idx 0), Γ(P, 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ))
    (hV : ∀ (σ : 𝒱.Idx 0) (t : 𝒲.Idx (0 + 1)),
      (P.presheaf.map (homOfLE (inf_le_left.trans inf_le_left :
          𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ 𝒲.inter t)).op).hom (c t)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ)
              (inf_le_inf_right (p₁ ⁻¹ᵁ U) (CechCochains.inter_le_omit 𝒲.U t.val j)))).op).hom
                (γ σ (𝒲.face t j)))
    (U' : X.Opens) (hle : U' ≤ U)
    (γ' : ∀ (σ : 𝒱.Idx 0) (t : 𝒲.Idx 0), Γ(P, 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ))
    (hV' : ∀ (σ : 𝒱.Idx 0) (t : 𝒲.Idx (0 + 1)),
      (P.presheaf.map (homOfLE (inf_le_left.trans inf_le_left :
          𝒲.inter t ⊓ p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ 𝒲.inter t)).op).hom (c t)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ)
              (inf_le_inf_right (p₁ ⁻¹ᵁ U') (CechCochains.inter_le_omit 𝒲.U t.val j)))).op).hom
                (γ' σ (𝒲.face t j)))
    (affine : ∀ {m : ℕ} (s : 𝒱.Idx m),
      IsAffineOpen (p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter s)) [IsSeparated p₁]
    (s : 𝒱.Idx 0) :
    let K {n : ℕ} (s : 𝒱.Idx n) :=
      𝒲.restrict (p₁ ≫ fX) (affine s)
    let small {n m : ℕ} (s : 𝒱.Idx n) (t : 𝒲.Idx m) :
        (K s).inter t = 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter s :=
      (restrict_inter 𝒲 (p₁ ≫ fX) (affine s) t).trans
        (inf_assoc _ _ _).symm
    let big {n m : ℕ} (s : 𝒱.Idx n) (t : 𝒲.Idx m) :
        (K s).inter t ≤ 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter s :=
      (small s t).le.trans (inf_le_inf_right _ (inf_le_inf_left _ (p₁.preimage_mono hle)))
    ∃ z : Γ(P, p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter s),
      ∀ (t : 𝒲.Idx 0) {O : P.Opens} (h : O ≤ (K s).inter t),
        rr (h.trans ((K s).inter_le_base t)) z =
          rr (h.trans (big s t)) (γ s t) - rr (h.trans (small s t).le) (γ' s t) := by
    intro K small big
    let x (s : 𝒱.Idx 0) : (K s).cochain 0 := fun t => rr (big s t) (γ s t)
    let y (s : 𝒱.Idx 0) : (K s).cochain 0 := fun t => rr (small s t).le (γ' s t)
    let := Scheme.OrderedAffineCoverOf.moduleSections (p₁ ≫ fX)
    suffices same : (K s).d (p₁ ≫ fX) 0 (x s) = (K s).d (p₁ ≫ fX) 0 (y s) by
      obtain ⟨z, hz⟩ := (K s).descendDifference (p₁ ≫ fX) (x s) (y s) same
      refine ⟨z, fun t {_} h => ?_⟩
      simpa only [x, y, rr, res_res] using! hz t h
    change (∀ t : 𝒲.Idx 1, Γ(P, 𝒲.inter t)) at c
    funext t
    change 𝒲.Idx 1 at t
    have left := congrArg (rr (big s t)) (hV s t)
    have right := congrArg (rr (small s t).le) (hV' s t)
    simp only [rr, res_res] at left right
    simp only [x, y, rr]
    erw [Scheme.OrderedAffineCoverOf.d_apply, Scheme.OrderedAffineCoverOf.d_apply]
    have both := left.symm.trans right
    erw [mapAlternating, mapAlternating] at both
    refine Eq.trans ?_ (both.trans ?_) <;> apply Finset.sum_congr rfl <;> intro j _ <;>
      erw [res_res] <;> rfl

open OModulePresheaf_exists_res_eq_sum_of_box_zigzag_of_exists_strip_eq_sum.G2aBody in
open G2bStripUniqueAux in
theorem _root_.AlgebraicGeometry.OModulePresheaf.exists_strip_res_sub_eq_sum_of_box_zigzag_of_le
    {k : Type u} [Field k] {X Y P : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
    [IsSeparated fX] [IsSeparated fY]
    (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (hP : IsPullback p₁ p₂ fX fY)
    (𝒲 : P.OrderedAffineCover) (𝒱 : Y.OrderedAffineCover)
    (c : (OModulePresheaf.unit (p₁ ≫ fX)).cochain 𝒲 1)
    (U : X.Opens) (_hU : IsAffineOpen U)
    (γ : ∀ (σ : 𝒱.Idx 0) (t : 𝒲.Idx 0), Γ(P, 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ))
    (e : ∀ σ : 𝒱.Idx 1, Γ(P, p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ))
    (hV : ∀ (σ : 𝒱.Idx 0) (t : 𝒲.Idx (0 + 1)),
      (P.presheaf.map (homOfLE (inf_le_left.trans inf_le_left :
          𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ 𝒲.inter t)).op).hom (c t)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ)
              (inf_le_inf_right (p₁ ⁻¹ᵁ U) (CechCochains.inter_le_omit 𝒲.U t.val j)))).op).hom
                (γ σ (𝒲.face t j)))
    (hH : ∀ (σ : 𝒱.Idx (0 + 1)) (t : 𝒲.Idx 0),
      (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ) inf_le_right :
          𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ)).op).hom (e σ)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_left (𝒲.inter t ⊓ p₁ ⁻¹ᵁ U)
              (p₂.preimage_mono (CechCochains.inter_le_omit 𝒱.U σ.val j)))).op).hom
                (γ (𝒱.face σ j) t))
    (U' : X.Opens) (hU' : IsAffineOpen U') (hle : U' ≤ U)
    (γ' : ∀ (σ : 𝒱.Idx 0) (t : 𝒲.Idx 0), Γ(P, 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ))
    (e' : ∀ σ : 𝒱.Idx 1, Γ(P, p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ))
    (hV' : ∀ (σ : 𝒱.Idx 0) (t : 𝒲.Idx (0 + 1)),
      (P.presheaf.map (homOfLE (inf_le_left.trans inf_le_left :
          𝒲.inter t ⊓ p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ 𝒲.inter t)).op).hom (c t)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ)
              (inf_le_inf_right (p₁ ⁻¹ᵁ U') (CechCochains.inter_le_omit 𝒲.U t.val j)))).op).hom
                (γ' σ (𝒲.face t j)))
    (hH' : ∀ (σ : 𝒱.Idx (0 + 1)) (t : 𝒲.Idx 0),
      (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ) inf_le_right :
          𝒲.inter t ⊓ p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ)).op).hom (e' σ)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_left (𝒲.inter t ⊓ p₁ ⁻¹ᵁ U')
              (p₂.preimage_mono (CechCochains.inter_le_omit 𝒱.U σ.val j)))).op).hom
                (γ' (𝒱.face σ j) t)) :
    ∃ g : ∀ i : 𝒱.Idx 0, Γ(P, p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter i),
      ∀ σ : 𝒱.Idx (0 + 1), (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ 𝒱.inter σ)
          (p₁.preimage_mono (hle)) : p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ ≤ p₁
            ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter σ)).op).hom (e σ) - e' σ
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_left (p₁ ⁻¹ᵁ U')
              (p₂.preimage_mono (CechCochains.inter_le_omit 𝒱.U σ.val j)))).op).hom
                (g (𝒱.face σ j)) := by
  have : IsSeparated p₁ :=
    MorphismProperty.of_isPullback hP.flip (inferInstance : IsSeparated fY)
  have affine {n : ℕ} (s : 𝒱.Idx n) :
      IsAffineOpen (p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter s) :=
    IsAffineOpen.inf_preimage_of_isPullback hP (isAffineOpen_top (Spec (.of k))) hU' le_top
      (Stacks.Cech.inter_isAffineOpen fY 𝒱.U 𝒱.isAffineOpen s.val) le_top rfl
  let K {n : ℕ} (s : 𝒱.Idx n) :=
    𝒲.restrict (p₁ ≫ fX) (affine s)
  have small {n m : ℕ} (s : 𝒱.Idx n) (t : 𝒲.Idx m) :
      (K s).inter t = 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter s :=
    (restrict_inter 𝒲 (p₁ ≫ fX) (affine s) t).trans
      (inf_assoc _ _ _).symm
  have big {n m : ℕ} (s : 𝒱.Idx n) (t : 𝒲.Idx m) :
      (K s).inter t ≤ 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter s :=
    (small s t).le.trans (inf_le_inf_right _ (inf_le_inf_left _ (p₁.preimage_mono hle)))
  have desc := verticalDifference fX p₁ p₂ 𝒲 𝒱 c U γ hV U' hle γ' hV' (@affine)
  let g (s : 𝒱.Idx 0) := (desc s).choose
  refine ⟨g, fun s => sections_ext (p₁ ≫ fX) (K s) _ _ ?_⟩
  intro t
  change 𝒲.Idx 0 at t
  refine horizontal (U := fun j => 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ 𝒱.inter (𝒱.face s j))
    (V := fun j => 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter (𝒱.face s j))
    (W := fun j => p₁ ⁻¹ᵁ U' ⊓ p₂ ⁻¹ᵁ 𝒱.inter (𝒱.face s j))
    (big s t) (small s t).le _ _ _ ((K s).inter_le_base t) _ _ _ (e s) (e' s)
    (fun j => γ (𝒱.face s j) t) (fun j => γ' (𝒱.face s j) t)
    (fun j => g (𝒱.face s j)) (hH s t) (hH' s t) ?_
  intro j
  have inc : (K s).inter t ≤ (K (𝒱.face s j)).inter t :=
    (small s t).le.trans ((inf_le_inf_left _
      (p₂.preimage_mono (CechCochains.inter_le_omit 𝒱.U s.val j))).trans (small (𝒱.face s j) t).ge)
  exact (desc (𝒱.face s j)).choose_spec t inc

end OModulePresheaf_exists_strip_res_sub_eq_sum_of_box_zigzag_of_le
end AlgebraicCurves.Cohomology.Sheaves.Proofs
end ProofImplementation
