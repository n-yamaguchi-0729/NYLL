/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Purity.PuncturedSpectrum
public import Nyll.SchemeTheory.LocalGeometry.GenericComplementPuncture
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction

/-!
# Local cover extensions at generic boundary points

At a generic point of an irreducible component of the complement, the
actual overlap of the local spectrum with the open is its puncture. Local
purity therefore supplies an extending cover, retaining an isomorphism on
the original overlap. This is the local input for Stacks `0EY7`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

universe u

attribute [local instance] AlgebraicGeometry.FiniteEtale.finiteEtaleOverCategory
attribute [local instance] AlgebraicGeometry.FiniteEtale.finiteEtaleHasPullbacksAlong

attribute [local instance] AlgebraicGeometry.FiniteEtale.finiteEtaleIsStableUnderBaseChangeAlong

/-- Purity at a generic boundary point extends the actual pulled-back cover
over its local spectrum, with the comparison on the original open overlap. -/
theorem exists_stalk_cover_extension_of_generic_complement
    {X : Scheme.{u}} (U : X.Opens)
    (x : genericPoints {z : X // z ∉ U})
    (hpurity : HasPuncturedPurity (X.presheaf.stalk x.val.val))
    (V : FiniteEtale U.toScheme) :
    ∃ W : FiniteEtale (Spec (X.presheaf.stalk x.val.val)),
      Nonempty
        ((pullback (Limits.pullback.fst (X.fromSpecStalk x.val.val) U.ι)).obj W ≅
          (pullback (Limits.pullback.snd (X.fromSpecStalk x.val.val) U.ι)).obj V) := by
  let q := X.fromSpecStalk x.val.val
  let j := Scheme.puncturedSpectrumInclusion (X.presheaf.stalk x.val.val)
  let e := Scheme.genericComplementPuncturedSpectrumPullbackIso U x
  let r := e.inv ≫ Limits.pullback.snd q U.ι
  have hej : Limits.pullback.fst q U.ι = e.hom ≫ j :=
    (Scheme.genericComplementPuncturedSpectrumPullbackIso_hom_inclusion U x).symm
  have her : Limits.pullback.snd q U.ι = e.hom ≫ r := by
    dsimp only [r]
    rw [← Category.assoc, e.hom_inv_id, Category.id_comp]
  obtain ⟨W, ⟨a⟩⟩ := (hasPuncturedPurity_iff _).mp hpurity ((pullback r).obj V)
  let ej : pullback (Limits.pullback.fst q U.ι) ≅ pullback j ⋙ pullback e.hom :=
    MorphismProperty.Over.pullbackComp (P := @IsFiniteEtale) (Q := ⊤)
      e.hom j (Limits.pullback.fst q U.ι) hej
  let er : pullback (Limits.pullback.snd q U.ι) ≅ pullback r ⋙ pullback e.hom :=
    MorphismProperty.Over.pullbackComp (P := @IsFiniteEtale) (Q := ⊤)
      e.hom r (Limits.pullback.snd q U.ι) her
  exact ⟨W, ⟨ej.app W ≪≫ (pullback e.hom).mapIso a ≪≫ (er.app V).symm⟩⟩

end AlgebraicGeometry.FiniteEtale
