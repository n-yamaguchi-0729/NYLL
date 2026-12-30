/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv

/-! # Flatness of saturated subschemes over a principal ideal domain -/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.IdealSheafData

private theorem flatQuotient {R A : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing A] (f : R →+* A) (I : Ideal A)
    (cancel : ∀ p : R, Irreducible p → ∀ x, f p * x ∈ I → x ∈ I) :
    ((Ideal.Quotient.mk I).comp f).Flat := by
  have saturated (a : R) : a ≠ 0 → ∀ x, f a * x ∈ I → x ∈ I := by
    induction a using WfDvdMonoid.induction_on_irreducible with
    | zero => exact fun h => (h rfl).elim
    | unit u hu =>
      obtain ⟨v, rfl⟩ := hu
      intro _ x hx
      have back := I.mul_mem_left (f (↑v⁻¹ : R)) hx
      rwa [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at back
    | mul a p ha hp ih =>
      intro _ x hx
      rw [map_mul, mul_assoc] at hx
      exact ih ha x (cancel p hp _ hx)
  let : Algebra R (A ⧸ I) := ((Ideal.Quotient.mk I).comp f).toAlgebra
  change Module.Flat R (A ⧸ I)
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
  intro y hy
  obtain ⟨⟨a, ha⟩, killed⟩ := (Submodule.mem_torsion_iff (R := R) y).mp hy
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  apply (Submodule.mem_bot _).mpr
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply saturated a (nonZeroDivisors.ne_zero ha)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_mul]
  exact killed

theorem flat_subschemeInclusion_comp_of_forall_mul_mem_of_isPrincipalIdealRing
    {O : Type u} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
    {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of O)) (J : X.IdealSheafData)
    (hsat : ∀ (ϖ : O), Irreducible ϖ → ∀ (U : X.affineOpens) (s : Γ(X, U)),
        X.presheaf.map (homOfLE (le_top : (U : X.Opens) ≤ ⊤)).op
            (q.appTop ((Scheme.ΓSpecIso (CommRingCat.of O)).inv ϖ)) * s ∈ J.ideal U →
          s ∈ J.ideal U) :
    Flat (J.subschemeι ≫ q) := by
  have : IsZariskiLocalAtSource @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  apply (IsZariskiLocalAtSource.iff_of_openCover J.subschemeCover.openCover).mpr
  intro U
  change X.affineOpens at U
  let f := (q.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom
  have flat := flatQuotient f (J.ideal U) (fun p hp => hsat p hp U)
  have chart := (J.subschemeCover_map_subschemeι U).trans (J.glueDataObjι_ι U)
  change Flat (J.subschemeCover.f U ≫ J.subschemeι ≫ q)
  erw [← Category.assoc, chart, Category.assoc,
    ← IsAffineOpen.SpecMap_appLE_fromSpec q (isAffineOpen_top _) U.property le_top,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, ← Spec.map_comp]
  exact (HasRingHomProperty.Spec_iff (P := @Flat)
    (φ := CommRingCat.ofHom ((Ideal.Quotient.mk (J.ideal U)).comp f))).mpr flat

theorem flat_subschemeInclusion_comp_of_forall_mul_mem_of_isDiscreteValuationRing
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of O)) (J : X.IdealSheafData)
    (hsat : ∀ (ϖ : O), Irreducible ϖ → ∀ (U : X.affineOpens) (s : Γ(X, U)),
        X.presheaf.map (homOfLE (le_top : (U : X.Opens) ≤ ⊤)).op
            (q.appTop ((Scheme.ΓSpecIso (CommRingCat.of O)).inv ϖ)) * s ∈ J.ideal U →
          s ∈ J.ideal U) :
    Flat (J.subschemeι ≫ q) :=
  flat_subschemeInclusion_comp_of_forall_mul_mem_of_isPrincipalIdealRing q J hsat

end AlgebraicGeometry.IdealSheafData
