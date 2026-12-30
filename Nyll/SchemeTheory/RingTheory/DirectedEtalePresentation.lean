/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.RingTheory.Henselian.Pair.Henselization.UniversalProperty
import StacksFrontier.Cotangent.Henselization
import Mathlib.CategoryTheory.Presentable.Directed

/-!
# Directed presentations of ind-étale algebras

We need a directed order, a colimit of the underlying rings and, for a
henselization, an augmentation to the original closed subscheme.
-/

@[expose] public section

open CategoryTheory Limits

universe u

variable {R : Type u} [CommRing R]

/-- Reindex an ind-étale presentation by a directed order, keeping the
specified colimit object and the algebra maps to it. -/
theorem CommAlgCat.exists_directed_etale_presentation (A : CommAlgCat.{u} R)
    (h : (CommAlgCat.etale R).ind.{u} A) :
    ∃ (I : Type u) (_ : PartialOrder I) (_ : IsDirected I (· ≤ ·)) (_ : Nonempty I)
      (D : I ⥤ CommAlgCat.{u} R) (ι : D ⟶ (Functor.const I).obj A),
      Nonempty (IsColimit ((forget₂ (CommAlgCat R) CommRingCat).mapCocone (Cocone.mk A ι))) ∧
      ∀ i, Algebra.Etale R (D.obj i) := by
  obtain ⟨J, _, _, c, hc⟩ := h
  obtain ⟨I, _, _, _, F, _⟩ := IsFiltered.exists_directed J
  let t := Cocone.mk A c.ι
  let t' := t.whisker F
  have ht : IsColimit t' := (Functor.Final.isColimitWhiskerEquiv F t).symm c.isColimit
  have := CommAlgCat.preservesColimitsOfShape_forget₂CommRingCat R I
  exact ⟨I, inferInstance, inferInstance, inferInstance, F ⋙ c.diag, t'.ι,
    ⟨isColimitOfPreserves _ ht⟩, fun i ↦ hc (F.obj i)⟩

/-- The augmentation to the original closed subscheme, obtained from the
canonical identification of the quotients. -/
noncomputable def henselizationAugmentation (I : Ideal R) :
    (henselization R I : Type u) →ₐ[R] R ⧸ I := by
  let H := (henselization R I : Type u)
  let J := I.map (algebraMap R H)
  let e : (R ⧸ I) ≃+* H ⧸ J := RingEquiv.ofBijective _ (bijective_quotientMap_henselization R I)
  refine { __ := e.symm.toRingHom.comp (Ideal.Quotient.mk J), commutes' := ?_ }
  intro a
  exact e.symm_apply_apply (Ideal.Quotient.mk I a)
