/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Obstruction.FaceDifference

/-!
# Comparing faces in one fiber

Transport every difference along its own coface. Thus the two terms
coming from adjacent missing faces take values in a single group.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Simplicial

universe u

namespace EtaleHomotopy.Whitehead.Obstruction

open Singular

variable {k : ℕ} {Z : TopCat.{u}} (x : layer k Z _⦋k + 3⦌) (j : Fin (k + 4))
    (u v : S Z _⦋k + 2⦌) (hu : Matching (actual ((layer k Z).δ j x)) u)
    (hv : Matching (actual ((layer k Z).δ j x)) v)

/-- The difference on a face as a class in the fiber at the ambient simplex. -/
def pushFace : (coefficients k Z).fiber x :=
  (coefficients k Z).transport (SimplexCategory.δ j) (y := x) rfl
    (difference u v (hu.symm.trans hv) (vertex ((layer k Z).δ j x))
      (hu.vertex_eq.symm.trans (vertex_actual _)) (hv.vertex_eq.symm.trans (vertex_actual _)))

theorem pushFace_add (w : S Z _⦋k + 2⦌) (hw : Matching (actual ((layer k Z).δ j x)) w) :
    pushFace x j u v hu hv + pushFace x j v w hv hw = pushFace x j u w hu hw := by
  unfold pushFace
  let t := (coefficients k Z).transport (SimplexCategory.δ j) (y := x) rfl
  refine (map_add (ConcreteCategory.hom t) _ _).symm.trans ?_
  exact congrArg t (difference_add u v w (hu.symm.trans hv) (hv.symm.trans hw)
    (vertex ((layer k Z).δ j x)) (hu.vertex_eq.symm.trans (vertex_actual _))
    (hv.vertex_eq.symm.trans (vertex_actual _)) (hw.vertex_eq.symm.trans (vertex_actual _)))

theorem pushFace_eq_zero : pushFace x j u v hu hv = 0 ↔
    (realize u).hom.HomotopicRel (realize v).hom (Set.range (Cell.inclusion (k + 2))) := by
  let t := (coefficients k Z).transportIso (SimplexCategory.δ j) (y := x) rfl
  have h := (ConcreteCategory.bijective_of_isIso t.hom).injective
  unfold pushFace
  refine (map_eq_zero_iff (ConcreteCategory.hom t.hom) h).trans ?_
  exact difference_eq_zero u v (hu.symm.trans hv) (vertex ((layer k Z).δ j x))
    (hu.vertex_eq.symm.trans (vertex_actual _)) (hv.vertex_eq.symm.trans (vertex_actual _))

end EtaleHomotopy.Whitehead.Obstruction
