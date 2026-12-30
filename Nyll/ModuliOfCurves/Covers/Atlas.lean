/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.Charts
public import Nyll.ModuliOfCurves.Covers.Descent
public import StacksFrontier.AlgebraicGeometry.Spaces.SmoothAtlas
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeEtale

/-!
# Finite étale covers by descent on an atlas

The full category of changes of charts is essential. The restriction
below keeps a cartesian transition over every arrow between the images
of two charts, including all comparison isomorphisms on the overlaps.
The comparison applies to smooth atlases and in particular to any
étale presentation of a Deligne–Mumford stack.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.StackCovers

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {W Y : CatFiberedInGroupoids.{u, u, u + 1, u + 1} (BigFppfOver B S hS)} (j : W ⟶ Y)

/-- Descent for a locally essentially surjective presentation, with no atlas choices. -/
theorem restrict_to_charts (h : HasLocalCharts j) :
    (Cover.restrict (base Y) (comparison j)).IsEquivalence := by
  let : Y.val.p.IsFibered := Y.isFiberedInGroupoids.isFibered
  let : (comparison j ⋙ Y.val.p).IsFibered := (charts_fibred j).isFibered
  exact Cover.restrict_descent_of_fullyFaithful.{u, u + 1, u + 1, 0}
    Y.isFiberedInGroupoids (charts_fibred j)
    (comparison_fibred j) (essImage_of_localCharts j h)

/-- The forward functor is restriction, including on all morphisms of covers. -/
def atlasEquivalence (h : HasLocalCharts j) : covers Y ≌ chartCovers j := by
  let := restrict_to_charts j h
  exact (Cover.restrict (base Y) (comparison j)).asEquivalence

/-- Two presentations give equivalent categories of descent data. -/
def changeAtlas {W' : CatFiberedInGroupoids.{u, u, u + 1, u + 1} (BigFppfOver B S hS)}
    (j' : W' ⟶ Y) (h : HasLocalCharts j) (h' : HasLocalCharts j') :
    chartCovers j ≌ chartCovers j' :=
  (atlasEquivalence j h).symm.trans (atlasEquivalence j' h')

/-- At a presented test the map on fiber groups is a topological isomorphism. -/
def atlasGroup (h : HasLocalCharts j) (a : Charts j) {Ω : Type u} [Field Ω]
    (z : Spec (.of Ω) ⟶ (base Y).obj ((comparison j).obj a)) :
    Aut (Cover.fiber (comparison j ⋙ base Y) a z) ≃ₜ*
      Aut (fiber Y ((comparison j).obj a) z) := by
  let := restrict_to_charts j h
  exact Cover.mapEquiv (base Y) (comparison j) a z

/-- The smooth presentation criterion supplies local charts in the fppf topology. -/
theorem localCharts_of_smooth (hg : IsRelativelySmooth B S hS j)
    (hs : HasRelativeProperty.{u, u, u + 1, u + 1} B S hS
      (Space.surjectiveMorphismProperty B S hS) j hg.choose) :
    HasLocalCharts j :=
  localEssSurj_of_isSurjective_isSmooth B S hS j hg.choose fun V y hy F hF e =>
    ⟨hs V y hy F hF e, hg.choose_spec V y hy F hF e⟩

/-- Any surjective étale atlas satisfies the local condition used for descent. -/
theorem localCharts_of_etale (hg : IsRelativelyEtale B S hS j)
    (hs : HasRelativeProperty.{u, u, u + 1, u + 1} B S hS
      (Space.surjectiveMorphismProperty B S hS) j hg.1) :
    HasLocalCharts j := by
  have h : IsRelativelySmooth B S hS j :=
    ⟨hg.1, fun V y hy F hF e => Space.isSmooth_of_isEtale B S hS
      (isAlgebraicSpace_yoneda B S hS (Over.mk V.hom)) (hg.2 V y hy F hF e)⟩
  exact localCharts_of_smooth j h hs

end Nyll.ModuliOfCurves.StackCovers
