/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Away.Basic
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.ClosedImmersionFactorsIff

import StacksFrontier.AlgebraicGeometry.ClosedImmersionFinitePresentation.Basic

/-! # Finite presentation of a closed condition

Test the local condition on two rings, the sections of the inverse
image and the quotient by the proposed equations. The two tests identify
the kernel on each affine open. Stacks Tag 01TV then applies directly.
-/

open CategoryTheory

namespace AlgebraicGeometry

universe u

private theorem kernel_of_affine_tests {C H : Scheme.{u}} (i : C ⟶ H) [IsClosedImmersion i]
    (U : H.affineOpens) (J : Ideal Γ(H, U.val))
    (test : ∀ (A : Type u) [CommRing A] (φ : Γ(H, U.val) →+* A),
      (∃ v : Spec (.of A) ⟶ C, v ≫ i = Spec.map (CommRingCat.ofHom φ) ≫ U.property.fromSpec) ↔
        J ≤ RingHom.ker φ) : i.ker.ideal U = J := by
  let α := i.app U.val
  let V := U.property.preimage i
  have cart : IsPullback V.fromSpec (Spec.map α) i U.property.fromSpec := by
    have := IsAffineOpen.isOpenImmersion_fromSpec V
    have := IsAffineOpen.isOpenImmersion_fromSpec U.property
    refine (IsOpenImmersion.isPullback (Spec.map α) V.fromSpec U.property.fromSpec i ?_ ?_).flip
    · dsimp only [α]
      rw [Scheme.Hom.app_eq_appLE]
      exact (U.property.SpecMap_appLE_fromSpec i V le_rfl).symm
    · erw [IsAffineOpen.opensRange_fromSpec, IsAffineOpen.opensRange_fromSpec]
  rw [i.ker_apply]
  refine le_antisymm ?_ ((test _ α.hom).mp ⟨V.fromSpec, ?_⟩)
  · let q := Ideal.Quotient.mk J
    obtain ⟨v, hv⟩ := (test _ q).mpr (by dsimp only [q]; rw [Ideal.mk_ker])
    let w := cart.lift v (Spec.map (CommRingCat.ofHom q)) hv
    have eq : α ≫ Spec.preimage w = CommRingCat.ofHom q := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage]
      exact cart.lift_snd _ _ hv
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change (CommRingCat.ofHom q).hom x = 0
    rw [← eq, CommRingCat.hom_comp, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
  · rw [CommRingCat.ofHom_hom]
    exact cart.w

public theorem
    exists_isClosedImmersion_locallyOfFinitePresentation_forall_factors_iff_of_fg_idealCut
    (H : Scheme.{u})
    (Q : ∀ (A : Type u) [CommRing A], (Spec (CommRingCat.of A) ⟶ H) → Prop)
    (hQmap : ∀ (A A' : Type u) [CommRing A] [CommRing A'] (φ : A →+* A') (u : Spec (CommRingCat.of
      A) ⟶ H),
      Q A u → Q A' (Spec.map (CommRingCat.ofHom φ) ≫ u))
    (hQloc : ∀ (A : Type u) [CommRing A] (u : Spec (CommRingCat.of A) ⟶ H) (ι : Type u) (r : ι → A),
      Ideal.span (Set.range r) = ⊤ →
      (∀ i, Q (Localization.Away (r i))
        (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (r i)))) ≫ u)) → Q A u)
    (hQcut : ∀ (U : H.Opens) (_hU : IsAffineOpen U) (B : Type u) [CommRing B]
      (e : Spec (CommRingCat.of B) ≅ (U : Scheme.{u})),
      ∃ J : Ideal B, J.FG ∧ ∀ (A : Type u) [CommRing A] (φ : B →+* A),
        Q A (Spec.map (CommRingCat.ofHom φ) ≫ e.hom ≫ U.ι) ↔ Ideal.map φ J = ⊥) :
    ∃ (C : Scheme.{u}) (ι : C ⟶ H), IsClosedImmersion ι ∧ LocallyOfFinitePresentation ι ∧
      ∀ (A : Type u) [CommRing A] (u : Spec (CommRingCat.of A) ⟶ H),
        (∃ v : Spec (CommRingCat.of A) ⟶ C, v ≫ ι = u) ↔ Q A u := by
  have cuts (U : H.Opens) (aff : IsAffineOpen U) (B : Type u) [CommRing B]
      (e : Spec (.of B) ≅ (U : Scheme.{u})) :=
    (hQcut U aff B e).imp fun _ witness => witness.2
  obtain ⟨C, i, closed, factors⟩ :=
    exists_isClosedImmersion_forall_factors_iff_of_idealCut H Q hQmap hQloc cuts
  refine ⟨C, i, closed, (locallyOfFinitePresentation_iff_fg_ker i).mpr ?_, factors⟩
  intro U
  obtain ⟨J, fg, equations⟩ := hQcut U.val U.property Γ(H, U.val) U.property.isoSpec.symm
  have eq := kernel_of_affine_tests i U J (by
    intro A _ φ
    rw [factors A, ← Ideal.map_eq_bot_iff_le_ker, ← equations A φ]
    rfl)
  exact eq.symm ▸ fg

end AlgebraicGeometry
