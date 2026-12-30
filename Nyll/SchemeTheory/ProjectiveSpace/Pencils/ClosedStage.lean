/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.FiniteFieldStage
public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.FieldDescent
public import Nyll.SchemeTheory.ProjectiveSpace.AmpleStage

/-!
# Simultaneous models of the section and closed complement

Enlarge the finite field once more to descend the closed immersion of
the smooth member. The complement of the open already defined over the
smaller field can now be given its reduced structure on the model.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry.SmoothPencil

open Scheme.Modules

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [Finite k] [IsAlgClosure k K]
    {X X₀ Y : Scheme.{u}}

/-- Descend the smooth member of the pencil while retaining a polarized
ambient model and a model of the closed complement. -/
theorem exists_member_finite_stage (p : X ⟶ Spec (.of K)) [IsProper p]
    (f : X₀ ⟶ Spec (.of k)) [IsProper f] (d : X ⟶ X₀)
    (s : IsPullback d p f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    {L : X₀.Modules} (hL : IsInvertible L) (ha : @IsAmple X₀ L hL.stacksLine)
    (V : X₀.Opens) (j : Y ⟶ X) [IsClosedImmersion j] [Smooth (j ≫ p)] :
    ∃ (l : Type u) (_ : Field l) (_ : Algebra l K), Finite l ∧ IsAlgClosure l K ∧
      ∃ (U T Z : Scheme.{u}) (g : U ⟶ Spec (.of l)) (x : X ⟶ U)
        (M : U.Modules) (hM : IsInvertible M) (h : T ⟶ Spec (.of l)) (y : Y ⟶ T)
        (j₀ : T ⟶ U) (i : Z ⟶ U), IsProper g ∧
        IsPullback x p g (Spec.map (CommRingCat.ofHom (algebraMap l K))) ∧
        @IsAmple X _ (hM.pullback x).stacksLine ∧ IsProper h ∧ Smooth h ∧
        IsPullback y (j ≫ p) h (Spec.map (CommRingCat.ofHom (algebraMap l K))) ∧
        j ≫ x = y ≫ j₀ ∧ IsClosedImmersion i ∧
        d.base ⁻¹' V = (x.base ⁻¹' Set.range i.base)ᶜ := by
  have := QuasiCompact.compactSpace_of_compactSpace f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := LocallyOfFiniteType.isLocallyNoetherian p
  obtain ⟨l, hl, hkl, hlK, hf, hc, U, T, a, g, x, v, y, su, hd, sx, -, sv⟩ :=
    exists_finite_field_stage f d p s j
  have sy := sv.paste_vert sx
  have := isProper_descendsAlong_surjective_inf_flat_inf_quasiCompact.{u}
  have : IsProper (v ≫ g) :=
    MorphismProperty.of_isPullback_of_descendsAlong sy.flip (fpqc_spec l K) inferInstance
  have : Smooth (v ≫ g) :=
    MorphismProperty.of_isPullback_of_descendsAlong sy.flip (fpqc_spec l K) inferInstance
  have : IsAffineHom a := MorphismProperty.of_isPullback (P := @IsAffineHom) su.flip inferInstance
  have : IsAffineHom x := MorphismProperty.of_isPullback (P := @IsAffineHom) sx.flip inferInstance
  let D : Closeds U := ⟨(a.base ⁻¹' V)ᶜ, (V.isOpen.preimage a.continuous).isClosed_compl⟩
  let I := Scheme.IdealSheafData.vanishingIdeal D
  refine ⟨l, hl, hlK, hf, hc, U, T, I.subscheme, g, x, _, hL.pullback a, v ≫ g, y, v,
    I.subschemeι, MorphismProperty.of_isPullback (P := @IsProper) su inferInstance, sx,
    (hL.pullback a).isAmple_pullback_of_isAffineHom (hL.isAmple_pullback_of_isAffineHom ha a) x,
    inferInstance, inferInstance, sy, sv.w.symm, inferInstance, ?_⟩
  have hD : Set.range I.subschemeι.base = (a.base ⁻¹' V)ᶜ :=
    I.range_subschemeι.trans (Scheme.IdealSheafData.coe_support_vanishingIdeal D)
  rw [hD, Set.preimage_compl, compl_compl, ← hd]
  rfl

end AlgebraicGeometry.SmoothPencil
