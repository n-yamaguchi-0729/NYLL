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
# Descending the graph open

After enlarging a finite field of definition of the ambient variety, the
open on which the pencil is a graph is the inverse image of an open on
the model. This gives a field of definition for its closed complement
without any regularity assumption on the complement.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry.SmoothPencil

open Scheme.Modules

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [Finite k] [IsAlgClosure k K]
    {X X₀ W : Scheme.{u}}

/-- Carry the polarization along the field extension needed to descend
a quasi-compact open immersion, and identify the open as a preimage. -/
theorem exists_open_finite_stage (p : X ⟶ Spec (.of K)) [IsProper p]
    (f : X₀ ⟶ Spec (.of k)) [IsProper f] (d : X ⟶ X₀)
    (s : IsPullback d p f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    {L : X₀.Modules} (hL : IsInvertible L) (ha : @IsAmple X₀ L hL.stacksLine)
    (w : W ⟶ X) [IsOpenImmersion w] :
    ∃ (l : Type u) (_ : Field l) (_ : Algebra l K), Finite l ∧ IsAlgClosure l K ∧
      ∃ (U : Scheme.{u}) (g : U ⟶ Spec (.of l)) (x : X ⟶ U)
        (M : U.Modules) (hM : IsInvertible M) (V : U.Opens), IsProper g ∧
        IsPullback x p g (Spec.map (CommRingCat.ofHom (algebraMap l K))) ∧
        @IsAmple U M hM.stacksLine ∧ Set.range w.base = x.base ⁻¹' V := by
  have := QuasiCompact.compactSpace_of_compactSpace f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := QuasiCompact.compactSpace_of_compactSpace p
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsNoetherian X := ⟨⟩
  have : NoetherianSpace W := w.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  obtain ⟨l, hl, hkl, hlK, hf, hc, U, V, a, g, x, v, b, su, -, sx, -, sv⟩ :=
    exists_finite_field_stage f d p s w
  have := open_of_scalar_extension sx sv
  have : IsAffineHom a := MorphismProperty.of_isPullback (P := @IsAffineHom) su.flip inferInstance
  refine ⟨l, hl, hlK, hf, hc, U, g, x, _, hL.pullback a, v.opensRange,
    MorphismProperty.of_isPullback (P := @IsProper) su inferInstance, sx,
    hL.isAmple_pullback_of_isAffineHom ha a, ?_⟩
  change Set.range w.base = x.base ⁻¹' Set.range v.base
  simpa only [Set.preimage_univ, Set.image_univ] using
    Scheme.image_preimage_eq_of_isPullback sv Set.univ

end AlgebraicGeometry.SmoothPencil
