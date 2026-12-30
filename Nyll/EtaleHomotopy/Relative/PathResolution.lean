/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.SingularTarget
public import Nyll.EtaleHomotopy.Relative.PathHomotopy
public import Nyll.EtaleHomotopy.Relative.PathRetraction
public import Nyll.EtaleHomotopy.Relative.FiberHomotopy

/-!
# The path model of the homotopy fiber of a pair

For a pointed arrow from S to T, use points of S together with paths
in the singular realization of T from their images to the marked vertex.
The comparison from the naive fiber assigns constant paths. We work
with strict pairs modulo pointed homotopies of squares throughout.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace EtaleHomotopy

namespace PointedPair

/-- Replace the target by its singular realization, then take the mapping path pair. -/
def pathResolution : PointedPair.{u} ⥤ PointedPair.{u} := singularTargets ⋙ pathPairs

/-- Constant paths over the unit of singular realization. -/
def toPathResolution : 𝟭 PointedPair.{u} ⟶ pathResolution :=
  toSingularTarget ≫ Functor.whiskerLeft singularTargets toPathPairs

theorem toPathResolution_left (A : PointedPair.{u}) :
    (toPathResolution.app A).left = A.singularTarget.pathSection :=
  Category.id_comp _

/-- The map on sources of the natural square is a pointed weak equivalence. -/
theorem toPathResolution_left_weakEquivalence (A : PointedPair.{u}) :
    pointedWeakEquivalences (toPathResolution.app A).left := by
  rw [toPathResolution_left]
  exact A.singularTarget.pathSection_weakEquivalence

end PointedPair

namespace PairHomotopyCategory

/-- The mapping path construction on homotopy classes of pairs. -/
def pathResolution : PairHomotopyCategory.{u} ⥤ PairHomotopyCategory.{u} :=
  CategoryTheory.Quotient.lift _ (PointedPair.pathResolution ⋙ quotient)
    (fun _ _ _ _ h => CategoryTheory.Quotient.sound _ ⟨h.some.singularTarget.pathPair⟩)

/-- Natural comparison from the original pair to its path model. -/
def toPathResolution : 𝟭 PairHomotopyCategory.{u} ⟶ pathResolution where
  app A := quotient.map (PointedPair.toPathResolution.app A.as)
  naturality A B a := by
    obtain ⟨c, rfl⟩ := quotient.map_surjective (X := A.as) (Y := B.as) a
    exact (quotient.map_comp _ _).symm.trans ((congrArg quotient.map
      (PointedPair.toPathResolution.naturality c)).trans (quotient.map_comp _ _))

/-- Source of the mapping path pair. -/
def pathSource : PairHomotopyCategory.{u} ⥤ HoPointedSSet.{u} :=
  pathResolution ⋙ source

/-- The comparison on sources is a natural isomorphism. -/
def sourcePathIso : source.{u} ≅ pathSource := by
  let η : source.{u} ⟶ pathSource := Functor.whiskerRight toPathResolution source
  haveI (A : PairHomotopyCategory.{u}) : IsIso (η.app A) :=
    isIso_pointedHomotopyType_map (PointedPair.toPathResolution_left_weakEquivalence A.as)
  haveI : IsIso η := NatIso.isIso_of_isIso_app η
  exact asIso η

/-- The homotopy fiber in the singular path model. -/
def homotopyFiber : PairHomotopyCategory.{u} ⥤ HoPointedSSet.{u} :=
  pathResolution ⋙ naiveFiber

/-- The comparison from the naive fiber by constant paths. -/
def naiveToHomotopy : naiveFiber.{u} ⟶ homotopyFiber :=
  Functor.whiskerRight toPathResolution naiveFiber

/-- The homotopy fiber maps to the enlarged source. -/
def homotopyToPathSource : homotopyFiber.{u} ⟶ pathSource :=
  Functor.whiskerLeft pathResolution fiberInclusion

/-- Compatibility of the two fiber maps with the source comparison. -/
theorem fiber_square :
    naiveToHomotopy.{u} ≫ homotopyToPathSource = fiberInclusion ≫ sourcePathIso.hom := by
  exact NatTrans.ext (funext fun A => fiberInclusion.naturality (toPathResolution.app A))

/-- The projection from the homotopy fiber to the original source. -/
def homotopyToSource : homotopyFiber.{u} ⟶ source :=
  homotopyToPathSource ≫ sourcePathIso.inv

/-- Constant paths followed by projection give the ordinary fiber inclusion. -/
theorem naiveToHomotopy_comp :
    naiveToHomotopy.{u} ≫ homotopyToSource = fiberInclusion := by
  rw [homotopyToSource, ← Category.assoc, fiber_square, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

end PairHomotopyCategory

end EtaleHomotopy
