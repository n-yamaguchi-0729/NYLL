/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Slices.Cohomology
public import Nyll.EtaleHomotopy.Pro.Slices.Isomorphism

/-!
# Changing representatives and reindexing a coefficient diagram

The question whether a pullback is invertible does not depend on the
representative of the component of the pro-map. For a reindexing map
the comparison is just the colimit comparison on the two slices.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite

universe w t v u v' u'

namespace EtaleHomotopy.Pro.Slice

variable {C : Type u} [Category.{v} C] {S : C} {D : Type u'} [Category.{v'} D]
  [HasFilteredColimitsOfSize.{t, max w t} D] (F : (Over S)ᵒᵖ ⥤ D)
  {P Q : Pro.{w, t} C} {i k : P.I} {j : Q.I}
  {b : P.diagram.obj i ⟶ S} {c : Q.diagram.obj j ⟶ S} {d : P.diagram.obj k ⟶ S}

/-- Invertibility may be checked on any representative of the pullback. -/
theorem isIso_pullback_of_rep (f : P ⟶ Q) (h : f.pull (Q.stage j c) = P.stage i b)
    (h' : f.pull (Q.stage j c) = P.stage k d) (hi : IsIso (pullback F f h)) :
    IsIso (pullback F f h') := by
  have he : (𝟙 P : P ⟶ P).pull (P.stage i b) = P.stage k d :=
    (Hom.id_pull _).trans (h.symm.trans h')
  have hz := pullback_comp F (𝟙 P) f he h
  generalize_proofs ho at hz
  revert ho hz
  rw [Category.id_comp]
  intro ho hz
  change pullback F f h' = _ at hz
  rw [hz]
  exact IsIso.comp_isIso' hi
    (inferInstanceAs (IsIso (extendMap F (restrict (𝟙 P) he))))

variable (P) {J : Type w} [Category.{t} J] [IsCofiltered J] (H : J ⥤ P.I) (j : J)
  (a : P.diagram.obj (H.obj j) ⟶ S)

/-- A reindexing is represented by the same map to the base. -/
theorem reindex_over :
    (P.reindexHom H).pull ((P.reindex H).stage j a) = P.stage (H.obj j) a :=
  congrArg (P.stage (H.obj j)) (Category.id_comp a)

/-- The pullback over a specified stage is the usual comparison of colimits
along the reindexing of its slice. -/
theorem pullback_reindex :
    pullback F (P.reindexHom H) (reindex_over P H j a) =
      colimit.pre ((overStage P a).diagram.op ⋙ F) (Over.post (X := j) H).op := by
  apply extend_hom_ext F (overStage (P.reindex H) (i := j) a)
  intro R
  let L := Over.post (X := j) H
  let f : (overStage P a).diagram.obj (L.obj R) ⟶
      (overStage (P.reindex H) (i := j) a).diagram.obj R := 𝟙 _
  refine (ι_pullback F (P.reindexHom H) (reindex_over P H j a)
    (u := L.obj R) (v := R) f rfl).trans ?_
  change F.map (𝟙 _).op ≫ extendι F (overStage P a) (L.obj R) = _
  rw [op_id, F.map_id, Category.id_comp]
  exact (colimit.ι_pre ((overStage P a).diagram.op ⋙ F) L.op (op R)).symm

end EtaleHomotopy.Pro.Slice
