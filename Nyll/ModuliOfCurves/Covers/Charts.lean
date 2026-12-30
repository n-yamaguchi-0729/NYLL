/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.Stack
public import StacksFrontier.AlgebraicGeometry.Stacks.LocalEssentialSurjectivity
public import StacksFrontier.CategoryTheory.Sites.Stack.FibredOneMorphismPullback

/-!
# The category of charts of an atlas

Objects of the presentation are tests of the atlas. Arrows are all
arrows between their images in the stack, so the changes of charts
include the isomorphisms over the identity in the stack. In particular
an automorphism at an image point need not lift to the atlas.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.StackCovers

open CategoryTheory AlgebraicGeometry

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {W Y : CatFiberedInGroupoids.{u, u, u + 1, u + 1} (BigFppfOver B S hS)} (j : W ⟶ Y)

/-- The category presented by the charts with all the change-of-chart arrows. -/
abbrev Charts := InducedCategory Y.val.obj j.hom.toFunctor.obj

/-- The fully faithful comparison with the stack. -/
abbrev comparison : Charts j ⥤ Y.val.obj := inducedFunctor j.hom.toFunctor.obj

/-- Finite étale data on the charts and all their overlaps. -/
abbrev chartCovers := Cover (comparison j ⋙ base Y)

/-- The projection of the presentation is fibred in groupoids. -/
theorem charts_fibred : (comparison j ⋙ Y.val.p).IsFiberedInGroupoids where
  exists_lift := by
    intro V U f a ha
    have ha' : W.val.p.obj a = U := (Functor.congr_obj j.hom.w a).symm.trans ha
    obtain ⟨b, g, hg⟩ := W.isFiberedInGroupoids.exists_lift f a ha'
    have h := Functor.isHomLift_map_of_comp_eq j.hom.w f g
    refine ⟨b, InducedCategory.homMk (j.hom.toFunctor.map g), ?_⟩
    exact IsHomLift.of_fac _ _ _ (IsHomLift.domain_eq Y.val.p f (j.hom.toFunctor.map g))
      (IsHomLift.codomain_eq Y.val.p f (j.hom.toFunctor.map g))
      (IsHomLift.fac Y.val.p f (j.hom.toFunctor.map g))
  unique_lift := by
    intro a b c f g k hk
    obtain ⟨l, ⟨hl, hlf⟩, hu⟩ := Y.isFiberedInGroupoids.unique_lift f.hom g.hom k hk
    exact ⟨InducedCategory.homMk l, ⟨hl, InducedCategory.hom_ext hlf⟩,
      fun m hm => InducedCategory.hom_ext (hu m.hom ⟨hm.1, congrArg (·.hom) hm.2⟩)⟩

/-- The comparison preserves cartesian arrows. -/
theorem comparison_fibred :
    (comparison j ⋙ Y.val.p).IsFibredOneMorphism Y.val.p (comparison j) where
  comp_eq := rfl
  map_isStronglyCartesian := by
    intro _ _ f _ _ a ha
    have := ha.toIsHomLift
    have := Functor.isHomLift_map_of_comp_eq (show comparison j ⋙ Y.val.p = _ from rfl) f a
    exact Y.isFiberedInGroupoids.isStronglyCartesian_homLift f ((comparison j).map a)

/-- Local existence of a chart, stated in terms of lifts of test objects. -/
def HasLocalCharts : Prop :=
  ∀ (U : BigFppfOver B S hS) (x : Y.val.p.Fiber U),
    ∃ R ∈ BigFppfOver.topology B S hS U,
      ∀ ⦃V : BigFppfOver B S hS⦄ ⦃k : V ⟶ U⦄, R.arrows k →
        ∃ (a : W.val.obj) (g : j.hom.toFunctor.obj a ⟶ x.val), Y.val.p.IsHomLift k g

/-- Local lifts of objects give local essential surjectivity on the fibers. -/
theorem essImage_of_localCharts [Y.val.p.IsFibered] (h : HasLocalCharts j)
    (U : BigFppfOver B S hS) (x : Y.val.p.Fiber U) :
    ∃ R ∈ BigFppfOver.topology B S hS U,
      ∀ ⦃V : BigFppfOver B S hS⦄ ⦃k : V ⟶ U⦄, R.arrows k →
        (Functor.fiberFunctorOfCompEq (comparison_fibred j).comp_eq V).essImage
          (Functor.pullbackFiber Y.val.p x k) := by
  obtain ⟨R, hR, hl⟩ := h U x
  refine ⟨R, hR, ?_⟩
  intro V k hk
  obtain ⟨a, g, hg⟩ := hl hk
  have := Y.isFiberedInGroupoids.isStronglyCartesian_homLift k g
  let e := Functor.IsCartesian.domainUniqueUpToIso Y.val.p k
    (Functor.IsPreFibered.pullbackMap x.property k) g
  refine ⟨⟨a, IsHomLift.domain_eq Y.val.p k g⟩, ⟨?_⟩⟩
  exact ⟨⟨e.hom, inferInstance⟩, ⟨e.inv, inferInstance⟩,
    Subtype.ext e.hom_inv_id, Subtype.ext e.inv_hom_id⟩

end Nyll.ModuliOfCurves.StackCovers
