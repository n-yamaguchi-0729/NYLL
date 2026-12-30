/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Module.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.Order.Lattice
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.Category.TopCat.Opens
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap

/-! # Restriction of a Čech zigzag to a strip -/

public section

open CategoryTheory CategoryTheory.Limits Opposite
universe u

namespace AlgebraicGeometry.OModulePresheaf

/-- The two edges through the off-diagonal entry cancel. -/
private theorem diagonal_difference {A : Type u} [CommRing A] {e c x y z a b : A}
    (row : e = x + -(y)) (column : c = y + -(z)) (boundary : a + -(b) = c) :
    e = (x - a) + -(z - b) := by
  linear_combination row + column + boundary

theorem exists_app_strip_eq_sum_of_box_zigzag_of_d_comap_slice_eq
    {k : Type u} [Field k] {X Y P : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
    (x₀ : Spec (CommRingCat.of k) ⟶ X)
    (p₁ : P ⟶ X) (p₂ : P ⟶ Y)
    (iY : Y ⟶ P) [IsClosedImmersion iY] (_hiY₁ : iY ≫ p₁ = fY ≫ x₀) (hiY₂ : iY ≫ p₂ = 𝟙 Y)
    (𝒲 : P.OrderedAffineCover)
    (c : (OModulePresheaf.unit (p₁ ≫ fX)).cochain 𝒲 1)
    (hcY : ∃ b : (OModulePresheaf.unit fY).cochain (𝒲.preimage iY) 0,
      (OModulePresheaf.unit fY).d (𝒲.preimage iY) 0 b = fun s =>
        (Y.presheaf.map (homOfLE ((𝒲.preimage_inter iY s).le)).op).hom
          ((iY.app (𝒲.inter s)).hom (c s)))
    (U : X.Opens) (_hU₀ : x₀ ⁻¹ᵁ U = ⊤)
    (γ : ∀ (σ : (𝒲.preimage iY).Idx 0) (t : 𝒲.Idx 0), Γ(P, 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ (𝒲.preimage
      iY).inter σ))
    (e : ∀ σ : (𝒲.preimage iY).Idx 1, Γ(P, p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ (𝒲.preimage iY).inter σ))
    (hV : ∀ (σ : (𝒲.preimage iY).Idx 0) (t : 𝒲.Idx (0 + 1)),
      (P.presheaf.map (homOfLE (inf_le_left.trans inf_le_left :
          𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ (𝒲.preimage iY).inter σ ≤ 𝒲.inter t)).op).hom (c t)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ (𝒲.preimage iY).inter σ)
              (inf_le_inf_right (p₁ ⁻¹ᵁ U)
                (CechCochains.inter_le_omit 𝒲.U t.val j)))).op).hom (γ σ (𝒲.face t j)))
    (hH : ∀ (σ : (𝒲.preimage iY).Idx (0 + 1)) (t : 𝒲.Idx 0),
      (P.presheaf.map (homOfLE (inf_le_inf_right (p₂ ⁻¹ᵁ (𝒲.preimage iY).inter σ) inf_le_right :
          𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ (𝒲.preimage iY).inter σ ≤
            p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ (𝒲.preimage iY).inter σ)).op).hom (e σ)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (P.presheaf.map (homOfLE (inf_le_inf_left (𝒲.inter t ⊓ p₁ ⁻¹ᵁ U)
              ((TopologicalSpace.Opens.map p₂.base).monotone
                (CechCochains.inter_le_omit (𝒲.preimage iY).U σ.val j)))).op).hom
                  (γ ((𝒲.preimage iY).face σ j) t)) :
    ∃ g : ∀ i : (𝒲.preimage iY).Idx 0, Γ(Y, iY ⁻¹ᵁ (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ (𝒲.preimage iY).inter i)),
      ∀ σ : (𝒲.preimage iY).Idx (0 + 1),
        (iY.app (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ (𝒲.preimage iY).inter σ)).hom (e σ)
        = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
            (Y.presheaf.map (homOfLE ((TopologicalSpace.Opens.map iY.base).monotone
              (inf_le_inf_left (p₁ ⁻¹ᵁ U)
              ((TopologicalSpace.Opens.map p₂.base).monotone
                (CechCochains.inter_le_omit (𝒲.preimage iY).U σ.val j))))).op).hom
                  (g ((𝒲.preimage iY).face σ j)) := by
  obtain ⟨primitive, exactOnSlice⟩ := hcY
  let region {n : ℕ} (s : 𝒲.Idx n) : Y.Opens :=
    iY ⁻¹ᵁ (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ (𝒲.preimage iY).inter s)
  have inside {n : ℕ} (s : 𝒲.Idx n) : region s ≤ (𝒲.preimage iY).inter s := by
    refine (iY.preimage_mono (inf_le_right : p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ (𝒲.preimage iY).inter s ≤
      p₂ ⁻¹ᵁ (𝒲.preimage iY).inter s)).trans ?_
    rw [← Scheme.Hom.comp_preimage, hiY₂]
    exact le_rfl
  have corner {n i j : ℕ} (s : 𝒲.Idx n) (r : 𝒲.Idx i) (t : 𝒲.Idx j)
      (hr : (𝒲.preimage iY).inter s ≤ (𝒲.preimage iY).inter r)
      (ht : (𝒲.preimage iY).inter s ≤ (𝒲.preimage iY).inter t) :
      region s ≤ iY ⁻¹ᵁ (𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ (𝒲.preimage iY).inter r) := by
    change region s ≤ (iY ⁻¹ᵁ 𝒲.inter t ⊓ iY ⁻¹ᵁ (p₁ ⁻¹ᵁ U)) ⊓
      iY ⁻¹ᵁ (p₂ ⁻¹ᵁ (𝒲.preimage iY).inter r)
    refine le_inf (le_inf ((inside s).trans (ht.trans ((𝒲.preimage_inter iY t).le))) ?_) ?_
    · exact iY.preimage_mono inf_le_left
    · exact iY.preimage_mono (inf_le_right.trans (p₂.preimage_mono hr))
  refine ⟨fun r => (iY.appLE _ _ (corner r r r le_rfl le_rfl)).hom (γ r r) -
    (Y.presheaf.map (homOfLE (inside r)).op).hom (primitive r), ?_⟩
  intro s
  have left : (𝒲.preimage iY).inter s ≤ (𝒲.preimage iY).inter (𝒲.face s 0) :=
    CechCochains.inter_le_omit (𝒲.preimage iY).U s.val 0
  have right : (𝒲.preimage iY).inter s ≤ (𝒲.preimage iY).inter (𝒲.face s 1) :=
    CechCochains.inter_le_omit (𝒲.preimage iY).U s.val 1
  have row := congrArg (iY.appLE _ _ (corner s s (𝒲.face s 0) le_rfl left)).hom
    (hH s (𝒲.face s 0))
  have column := congrArg (iY.appLE _ _ (corner s (𝒲.face s 1) s right le_rfl)).hom
    (hV (𝒲.face s 1) s)
  have boundary := congrArg (Y.presheaf.map (homOfLE (inside s)).op).hom
    ((d_apply (OModulePresheaf.unit fY) (𝒲.preimage iY) 0 primitive s).symm.trans
      (congrFun exactOnSlice s))
  erw [Fin.sum_univ_two] at row column boundary ⊢
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
    neg_smul] at row column boundary ⊢
  erw [map_add, map_neg] at row column boundary
  erw [map_sub, map_sub]
  erw [unit_res_apply (π := fY), unit_res_apply (π := fY)] at boundary
  have before {U V : P.Opens} {W : Y.Opens} (h : W ≤ iY ⁻¹ᵁ V) (k : V ≤ U) (x : Γ(P, U)) :
      (iY.appLE V W h).hom ((P.presheaf.map (homOfLE k).op).hom x) =
        (iY.appLE U W (h.trans (iY.preimage_mono k))).hom x :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (iY.map_appLE h (homOfLE k).op)) x
  have after {U : P.Opens} {V W : Y.Opens} (h : V ≤ iY ⁻¹ᵁ U) (k : W ≤ V) (x : Γ(P, U)) :
      (Y.presheaf.map (homOfLE k).op).hom
          ((iY.appLE U V h).hom x) =
        (iY.appLE U W (k.trans h)).hom x :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (iY.appLE_map h (homOfLE k).op)) x
  have twice {U V W : Y.Opens} (h : W ≤ V) (k : V ≤ U) (x : Γ(Y, U)) :
      (Y.presheaf.map (homOfLE h).op).hom ((Y.presheaf.map (homOfLE k).op).hom x) =
        (Y.presheaf.map (homOfLE (h.trans k)).op).hom x := by
    change (Y.presheaf.map (homOfLE k).op ≫ Y.presheaf.map (homOfLE h).op).hom x = _
    rw [← Functor.map_comp]
    rfl
  erw [before, before, before] at row column
  erw [twice, twice, twice, Scheme.Hom.app_eq_appLE, after] at boundary
  erw [after, after, twice, twice, Scheme.Hom.app_eq_appLE]
  exact diagonal_difference row column boundary

end AlgebraicGeometry.OModulePresheaf
