/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.Sections
public import Nyll.EtaleHomotopy.Hypercover.PathBoundary
public import Nyll.EtaleHomotopy.Hypercover.PathFunctor

/-!
# Naturality of prisms and relative boundaries

An extension of a prism over a specified image prism yields an extension
of the corresponding path simplex over the specified image path.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.EtaleDiagram

open MonoidalCategory

variable {X Y S : Scheme.{u}} {U : EtaleDiagram X allDegrees} {V : EtaleDiagram Y allDegrees}
  {f : X ⟶ Y} (φ : U.Hom V f) {n : ℕ}

/-- A prescribed image of a matching family gives the prescribed map on the boundary. -/
theorem Hom.boundaryMap_postcomp (b : S ⟶ (U.prior n trivial).matching)
    (z : V.sections ((b ≫ (U.prior n trivial).matchingπ) ≫ f) _⦋n⦌)
    (h : b ≫ (φ.prior n trivial).matchingMap = z.val ≫ V.comparison n trivial) :
    U.boundaryMap b ≫ φ.postcomp _ = (∂Δ[n]).ι ≫ SSet.yonedaEquiv.symm z := by
  apply boundary_hom_ext
  intro m a hm
  have e := congrArg (· ≫ (V.prior n trivial).face a hm) h
  rw [Category.assoc, Hom.matchingMap_face, ← Category.assoc, Category.assoc z.val,
    comparison_face] at e
  change (φ.postcomp _).app _ ((U.boundaryMap b).app _ (boundarySimplex a hm)) =
    (SSet.yonedaEquiv.symm z).app _ (SSet.stdSimplex.objEquiv.symm a)
  rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
  apply Subtype.ext
  change ((U.boundaryMap b).app _ (boundarySimplex a hm)).val ≫ φ.app m trivial = _
  rw [U.boundaryMap_app]
  exact e

variable (p : S ⟶ X)

/-- Evaluation of a family of paths commutes with a map of diagrams. -/
theorem Hom.uncurryPath_postcomp {K : SSet.{u}} (g : K ⟶ U.path.sections p) :
    U.uncurryPath p g ≫ φ.postcomp p =
      V.uncurryPath (p ≫ f) (g ≫ φ.pathMap.postcomp p) := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext ?_
  let a := SSet.stdSimplex.objEquiv z.2
  change ((g.app m z.1).val ≫ U.pathEval m.unop.len a) ≫ φ.app m.unop.len trivial =
    ((g.app m z.1).val ≫ φ.pathMap.app m.unop.len trivial) ≫ V.pathEval m.unop.len a
  rw [Category.assoc, Category.assoc, φ.pathMap_eval]

/-- The endpoint of a prism defined by a simplex of paths. -/
theorem endMap_uncurryPath (e : Fin 2) (z : U.path.sections p _⦋n⦌)
    (y : U.sections p _⦋n⦌) (h : z.val ≫ (U.endpoint e).app n trivial = y.val) :
    Prism.endMap _ e ≫ U.uncurryPath p (SSet.yonedaEquiv.symm z) =
      SSet.yonedaEquiv.symm y := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  change ((SSet.yonedaEquiv.symm z).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))).val ≫
    (U.endpoint e).app n trivial = _
  rw [SSet.yonedaEquiv_symm_app_objEquiv_symm, op_id, CategoryTheory.Functor.map_id,
    types_id_apply, h]

/-- A lift of the entire prism realizes the given simplex in the image path space. -/
theorem Hom.pathLift_pathMap (t : prism n ⟶ U.sections p)
    (z : V.path.sections (p ≫ f) _⦋n⦌)
    (h : t ≫ φ.postcomp p = V.uncurryPath (p ≫ f) (SSet.yonedaEquiv.symm z)) :
    U.pathLift p t ≫ φ.pathMap.app n trivial = z.val := by
  apply V.path_ext
  · rw [Category.assoc, φ.pathMap.w, pathLift_π_assoc, z.property]
  intro m a e
  have eq := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋m⦌)) (Prism.pair a e)
  have ev := congrArg (fun w : V.sections (p ≫ f) _⦋m⦌ => w.val) eq
  change (t.app _ (Prism.pair a e)).val ≫ φ.app m trivial =
    ((SSet.yonedaEquiv.symm z).app _ (SSet.stdSimplex.objEquiv.symm a)).val ≫
      V.pathEval m e at ev
  rw [SSet.yonedaEquiv_symm_app_objEquiv_symm, sections_map_val, Category.assoc] at ev
  rw [Category.assoc, ← φ.pathMap.naturality_assoc, φ.pathMap_eval, ← Category.assoc
    (U.path.map a trivial trivial), ← Category.assoc, pathLift_eval, ev]

end EtaleHomotopy.EtaleDiagram
