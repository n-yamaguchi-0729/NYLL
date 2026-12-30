/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Bisimplicial.RowPullback
public import Nyll.EtaleHomotopy.Bisimplicial.RowSections
public import Nyll.EtaleHomotopy.Site.SystemBaseChange

/-!
# Base change of the universal section of a row

Evaluate both sections on the whole levels. Their components there
are the summands of the horizontal system at the identity operator.
The result follows from compatibility of these systems with pullback.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Bisimplicial

variable {X Y : Index ⥤ Scheme.{u}} (f : Y ⟶ X) (R : Ab.{u + 1}) (p : ℕ)

/-- The vertical simplicial map at a prescribed horizontal degree. -/
abbrev rowMap := Functor.whiskerLeft (row (op ⦋p⦌)) f

theorem rowGenerator_system {F : AbelianSheaf X} (g : (rowResolution X R).obj (p + 1) ⟶ F) :
    (systemAdjunction (row (op ⦋p⦌) ⋙ X) _).homEquiv ((Functor.const _).obj R) _
        (rowGenerator X R p ≫ (rowRestriction X p).map g) =
      rowEvaluation ((systemAdjunction X _).homEquiv (rowSystem R p) F g) := by
  erw [rowGenerator_map, systemAdjunction_constant, rowSectionsEquiv_cone]

/-- The pullback of the universal section along the simplicial map on each row. -/
theorem rowGenerator_pullback :
    (sheafOfSystemPullback (rowMap f p) _).hom.app ((Functor.const _).obj R) ≫
        (inverseImage (rowMap f p)).map (rowGenerator X R p) ≫
          (reindexPullbackHom f (row (op ⦋p⦌))).app ((rowResolution X R).obj (p + 1)) =
      rowGenerator Y R p ≫ (rowRestriction Y p).map ((rowComparison f R).app (p + 1)) := by
  let a := row (op ⦋p⦌)
  let P := (rowResolution X R).obj (p + 1)
  let F := (inverseImage f).obj P
  let V := (rowRestriction Y p).obj F
  apply ((systemAdjunction (a ⋙ Y) _).homEquiv ((Functor.const _).obj R) V).injective
  apply (cancel_mono ((levelSystemPushforward (rowMap f p) _).hom.app V)).mp
  erw [sheafOfSystemPullback_homEquiv, Adjunction.homEquiv_naturality_left,
    reindexPullbackHom_homEquiv, rowGenerator_system, rowGenerator_system]
  apply NatTrans.ext
  funext k
  have h := congrArg (fun g => g.app (a.op.obj k))
    (sheafOfSystemPullback_unit f (rowSystem R p))
  erw [NatTrans.comp_app] at h
  erw [NatTrans.comp_app, levelSystemPushforward_reindex]
  exact (congrArg (rowι R (op ⦋p⦌, k.unop) (𝟙 _) ≫ ·) h.symm).trans
    (Category.assoc _ _ _).symm

end EtaleHomotopy.Bisimplicial
