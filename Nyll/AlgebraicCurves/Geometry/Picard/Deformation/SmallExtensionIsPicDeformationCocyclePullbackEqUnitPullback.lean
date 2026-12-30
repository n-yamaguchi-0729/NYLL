/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ext
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.OrderedAffineCoverCochainPullback
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Deformation.CechObstruction
public import Nyll.AlgebraicCurves.Cohomology.Cech.Trivializations.RefinementTransitionEq
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.UnitAutSectionComapRefinementEqAppLE
public import Nyll.AlgebraicCurves.Geometry.Deformation.SmallExtensionIsFibreReadingAppLE
public import Nyll.AlgebraicCurves.Geometry.Deformation.SmallExtensionIsFibreReadingZeroAddMulNegRestrictIsFibreReading
public import Nyll.AlgebraicCurves.Cohomology.Cech.Trivializations.IsUnitTransitionTransitionFaceMulEq

public import Nyll.AlgebraicCurves.Geometry.Picard.Deformation.SmallExtensionIsoUnitIsPicDeformationCocycle
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.LinearMapApplyEqUnitPullback

/-! # Refinement of infinitesimal transitions

Work with frames whose reductions already agree with the given
trivialisation. A reversed edge inverts its transition, and inversion
negates its infinitesimal part. A collapsed edge contributes zero.
-/

public section

open CategoryTheory CategoryTheory.Limits IsLocalRing
universe u

namespace AlgebraicGeometry.SmallExtension
open Scheme.TwoAffineOpenCover Scheme.Modules

private theorem ordered_pair {A : Type*} [LinearOrder A] (v : Fin 2 → A)
    (p : Equiv.Perm (Fin 2)) (lt : v (p 0) < v (p 1)) :
    Function.Injective v ∧ Tuple.sort v = p := by
  have strict : StrictMono (v ∘ p) := by
    intro i j ij
    fin_cases i <;> fin_cases j <;> first | exact lt | exact absurd ij (by decide)
  constructor
  · intro a b eq
    obtain ⟨i, rfl⟩ := p.surjective a
    obtain ⟨j, rfl⟩ := p.surjective b
    exact congrArg p (strict.injective eq)
  · symm
    rw [Tuple.eq_sort_iff]
    refine ⟨strict.monotone, ?_⟩
    intro i j _ same
    exact (congrArg p (strict.injective same)).le

private theorem reverse_edge {R : Type*} [CommRing R] (x y : R)
    (inv : x * y = 1) (sq : (y - 1) * (y - 1) = 0) : x - 1 = -(y - 1) := by
  have right : y * (1 - (y - 1)) = 1 := by linear_combination -sq
  rw [left_inv_eq_right_inv inv right]
  abel

theorem exists_isPicDeformationCocycle_pullback_eq_unitPullback
    {B₁ : Type u} [CommRing B₁] {k : Type u} [Field k]
    (V : Type u) [AddCommGroup V] [Module k V] [Module B₁ V] (ι : V →ₗ[B₁] B₁)
    (hJ : ∀ v w : V, ι v * ι w = 0)
    {X X' X₀ X₀' Xk Xk' : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of B₁)) (f' : X' ⟶ Spec (CommRingCat.of B₁))
    (g : X₀ ⟶ X) [IsAffineHom g] (g' : X₀' ⟶ X') [IsAffineHom g']
    (fk : Xk ⟶ Spec (CommRingCat.of k)) (fk' : Xk' ⟶ Spec (CommRingCat.of k))
    (i : Xk ⟶ X) [IsAffineHom i] (i' : Xk' ⟶ X') [IsAffineHom i']
    (h : X' ⟶ X) (hh : h ≫ f = f')
    (h₀ : X₀' ⟶ X₀) (hh₀ : h₀ ≫ g = g' ≫ h)
    (hk : Xk' ⟶ Xk) (hhk : hk ≫ i = i' ≫ h) (hfk : hk ≫ fk = fk')
    (𝒰 : X.OrderedAffineCover) (𝒲 : X'.OrderedAffineCover) (lam : 𝒲.ι → 𝒰.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒰.U (lam w))
    (hlamk : ∀ w, (𝒲.preimage i').U w ≤ hk ⁻¹ᵁ (𝒰.preimage i).U (lam w))
    (M : X.Modules) (φ₀ : (Scheme.Modules.pullback g).obj M ≅ SheafOfModules.unit X₀.ringCatSheaf)
    (w : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk).cochain (𝒰.preimage i) 1)
    (hw : IsPicDeformationCocycle V ι f fk i g 𝒰 M φ₀ w) :
    ∃ w' : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk').cochain (𝒲.preimage i') 1,
      (∀ ξ : Module.Dual k V,
        w' ξ = OModulePresheaf.unitPullback (πX := fk') hk
          (𝒲.preimage i') (𝒰.preimage i) lam hlamk 1 (w
          ξ)) ∧
      IsPicDeformationCocycle V ι f' fk' i' g' 𝒲 ((Scheme.Modules.pullback h).obj M)
        (((Scheme.Modules.pullbackComp g' h).app M) ≪≫
          ((Scheme.Modules.pullbackCongr hh₀.symm).app M) ≪≫
          ((Scheme.Modules.pullbackComp h₀ g).app M).symm ≪≫
          (Scheme.Modules.pullback h₀).mapIso φ₀ ≪≫
          Scheme.Modules.pullbackUnitIso h₀)
        w' := by
  classical
  obtain ⟨τ, base, read⟩ := hw.adapted
  obtain ⟨σ, chart, same, forward, backward⟩ :=
    CechTrivialisation.exists_refinement_transition_eq h 𝒰 𝒲 lam hlam M τ
  let K := 𝒰.preimage i
  let L := 𝒲.preimage i'
  obtain ⟨T, act⟩ := OModulePresheaf.exists_linearMap_apply_eq_unitPullback fk' fk hk hfk L K
    lam hlamk 1
  refine ⟨T.comp w, fun ξ => act (w ξ), σ, fun _ => 1, fun _ => 1, fun _ => one_mul _, ?_, ?_⟩
  · intro a
    refine Eq.trans ?_ (unitAutSection_comap_refinement_eq_appLE g g' h h₀ hh₀ 𝒰 𝒲 lam
      hlam M τ σ a (chart a) φ₀).symm
    erw [base, Iso.symm_self_id, unitAutSection_refl, map_one, map_one]
    rfl
  intro s
  simp only [map_one, mul_one]
  let value := (LinearMap.proj (R := k) (φ := fun t : L.Idx 1 =>
    (OModulePresheaf.unit fk').obj (L.inter t)) s).comp (T.comp w)
  have compute (ξ) : value ξ =
      OModulePresheaf.unitPullback (πX := fk') hk L K lam hlamk 1 (w ξ) s :=
    congrFun (act (w ξ)) s
  obtain ⟨zero, _, _, neg, _, _⟩ :=
    isFibreReading_zero_add_mul_neg_restrict_and_exists_isFibreReading
    V ι f' fk' i' (𝒲.inter s) (L.inter s) (𝒲.preimage_inter i' s).le
  change IsFibreReading V ι f' fk' i' _ _ (𝒲.preimage_inter i' s).le (σ.transition s - 1) value
  let v := lam ∘ s.val
  have transport (inj : Function.Injective v)
      (z : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk').obj (L.inter s))
      (hz : ∀ ξ, z ξ = (hk.appLE (K.inter (L.sortIdx K lam s inj)) (L.inter s)
        (L.inter_le_preimage_inter_sortIdx hk K lam hlamk s inj)).hom
          (w ξ (L.sortIdx K lam s inj))) :=
    IsFibreReading.appLE_of_comp_eq V ι f f' fk fk' i i' h hh hk hhk hfk
      _ _ _ (𝒲.inter s) (𝒲.inter_le_preimage_inter_sortIdx h 𝒰 lam hlam s inj)
      (L.inter s) (𝒲.preimage_inter i' s).le
      (L.inter_le_preimage_inter_sortIdx hk K lam hlamk s inj)
      _ _ z hz (read (𝒲.sortIdx 𝒰 lam s inj))
  rcases lt_trichotomy (v 0) (v 1) with lt | eq | gt
  · obtain ⟨inj, sorted⟩ := ordered_pair v (Equiv.refl _) lt
    have pulled := transport inj value (by
      intro ξ
      erw [compute, OModulePresheaf.unitPullback_apply_of_injective hk L K lam hlamk 1 (w ξ) s inj,
        show Tuple.sort (lam ∘ s.val) = Equiv.refl _ from sorted, Equiv.Perm.sign_refl,
        Units.val_one, one_smul]
      rfl)
    rw [map_sub, map_one] at pulled
    rw [forward s inj lt]
    exact pulled
  · have collapsed : value = 0 := by
      ext ξ
      rw [compute]
      exact OModulePresheaf.unitPullback_apply_of_not_injective hk L K lam hlamk 1 (w ξ) s
        (fun inj => (by decide : (0 : Fin 2) ≠ 1) (inj eq))
    rw [same s eq, sub_self, collapsed]
    exact zero
  · obtain ⟨inj, sorted⟩ := ordered_pair v (Equiv.swap 0 1) gt
    have pulled := transport inj (-value) (by
      intro ξ
      erw [LinearMap.neg_apply, compute,
        OModulePresheaf.unitPullback_apply_of_injective hk L K lam hlamk 1 (w ξ) s inj,
        show Tuple.sort (lam ∘ s.val) = Equiv.swap 0 1 from sorted,
        Equiv.Perm.sign_swap (by decide), Units.val_neg, Units.val_one, neg_smul, one_smul,
        neg_neg]
      rfl)
    rw [map_sub, map_one] at pulled
    have sq := pulled.mul_eq_zero pulled hJ
    have opposite := neg _ _ pulled
    rw [neg_neg] at opposite
    rw [reverse_edge _ _ (backward s inj gt) sq]
    exact opposite

end AlgebraicGeometry.SmallExtension
