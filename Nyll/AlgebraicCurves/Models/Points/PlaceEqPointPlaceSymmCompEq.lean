module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Models.Construction.Basic

/-!
# Curve Model place eq of point Equiv Place symm comp eq
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Models.Proofs.CurveModel_place_eq_of_pointEquivPlace_symm_comp_eq

open CategoryTheory AlgebraicGeometry AlgebraicCurve

universe u v

theorem _root_.AlgebraicCurve.CurveModel.place_eq_of_pointEquivPlace_symm_comp_eq
    {K : Type u} [Field K] [IsAlgClosed K] {L : Type v} [Field L] [Algebra K L]
    (𝔐 : AlgebraicCurve.CurveModel K L)
    {X B : Scheme.{u}} (πX : X ⟶ B) (s : Spec (CommRingCat.of K) ⟶ B)
    (e : 𝔐.C ⟶ CategoryTheory.Limits.pullback πX s) (he : IsIso e)
    (he_snd : e ≫ CategoryTheory.Limits.pullback.snd πX s = 𝔐.toBase)
    (P Q : Place K L)
    (h : (𝔐.pointEquivPlace.symm P).val ≫ e ≫ CategoryTheory.Limits.pullback.fst πX s =
      (𝔐.pointEquivPlace.symm Q).val ≫ e ≫ CategoryTheory.Limits.pullback.fst πX s) :
    P = Q := by
  let u := (𝔐.pointEquivPlace.symm P).val ≫ e ≫ Limits.pullback.fst πX s
  have over : u ≫ πX = 𝟙 (Spec (CommRingCat.of K)) ≫ s := by
    dsimp only [u]
    rw [Category.assoc, Category.assoc, Limits.pullback.condition,
      ← Category.assoc e, he_snd, ← Category.assoc, (𝔐.pointEquivPlace.symm P).property]
  let lift := Limits.pullback.lift u (𝟙 (Spec (CommRingCat.of K))) over
  have recover (R : Place K L)
      (first : (𝔐.pointEquivPlace.symm R).val ≫ e ≫ Limits.pullback.fst πX s = u) :
      (𝔐.pointEquivPlace.symm R).val = lift ≫ inv e := by
    have factor : (𝔐.pointEquivPlace.symm R).val ≫ e = lift := by
      apply Limits.pullback.hom_ext
      · rw [Category.assoc, first]
        exact (Limits.pullback.lift_fst u _ over).symm
      · rw [Category.assoc, he_snd, (𝔐.pointEquivPlace.symm R).property]
        exact (Limits.pullback.lift_snd u _ over).symm
    rw [← factor, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  exact 𝔐.pointEquivPlace.symm.injective
    (Subtype.ext ((recover P rfl).trans (recover Q h.symm).symm))

end AlgebraicCurves.Models.Proofs.CurveModel_place_eq_of_pointEquivPlace_symm_comp_eq
end ProofImplementation
