/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.SliceNeighborhood
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# Restriction of a left Kan extension to a slice

Near an object of the slice, evaluation of a left Kan extension can
be computed using just the neighborhoods refining the specified one.
The projection from this subdiagram is initial by cofilteredness.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace EtaleHomotopy.SliceNeighborhood

variable {C D A : Type*} [Category* C] [Category* D] [Category* A]
  (F : C ⥤ D) [RepresentablyFlat F] (W : C) (H : Cᵒᵖ ⥤ A)
  [F.op.HasPointwiseLeftKanExtension H]

/-- Restrict the left Kan extension unit along the slice projection. -/
abbrev sliceUnit :
    (Over.forget W).op ⋙ H ⟶ (Over.post (X := W) F).op ⋙
      (Over.forget (F.obj W)).op ⋙ F.op.leftKanExtension H :=
  Functor.whiskerLeft (Over.forget W).op (F.op.leftKanExtensionUnit H)

/-- The restriction is a pointwise left Kan extension over the slice. -/
def pointwise :
    (Functor.LeftExtension.mk _ (sliceUnit F W H)).IsPointwiseLeftKanExtension := by
  rintro ⟨p⟩
  let G := (structuredArrowOpEquivalence (Over.post F) p).functor
  let L := (equivalence F p).functor.op ⋙ (Over.forget (center F p)).op ⋙
    (structuredArrowOpEquivalence F p.left).functor
  let E := Functor.LeftExtension.mk _ (sliceUnit F W H)
  let E' := Functor.LeftExtension.mk _ (F.op.leftKanExtensionUnit H)
  exact Functor.Final.isColimitWhiskerEquiv G (E.coconeAt (op p))
    ((Functor.Final.isColimitWhiskerEquiv L (E'.coconeAt (op p.left))).symm
      (F.op.isPointwiseLeftKanExtensionLeftKanExtensionUnit H (op p.left)))

/-- Restriction along a slice projection commutes with this Kan extension. -/
theorem isLeftKanExtension :
    ((Over.forget (F.obj W)).op ⋙ F.op.leftKanExtension H).IsLeftKanExtension
      (sliceUnit F W H) :=
  (pointwise F W H).isLeftKanExtension

end EtaleHomotopy.SliceNeighborhood
