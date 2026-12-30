/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.Stack
public import Nyll.ModuliOfCurves.Stacks.Pointed
public import Nyll.ModuliOfCurves.Configuration.Small

/-!
# The representable morphism associated to a cartesian finite étale cover

The total category consists of an object and one section of the cover
above that object. Its actual 2-fiber product with a scheme is represented
by a finite étale scheme over that scheme. In particular the total
category over a DM stack is itself DM.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.StackCovers

open CategoryTheory AlgebraicGeometry Markings Nyll.ModuliOfCurves.Configuration
open CategoryTheory.PresheafOfCategories

universe u w

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

private theorem onSlice {r : BigFppfOver B S hS ⥤ Scheme.{u}}
    (he : r = BigFppfOver.toScheme B S hS) (X : Cover r) :
    ∃ V : BigFppfOver B S hS, IsFiniteEtale V.hom.hom ∧
      Nonempty (PointwiseEquiv (X.toFamily.markings Unit) (yoneda.obj V)) := by
  subst r
  let F := X.toFamily
  let : IsFiniteEtale F.atIdentity.hom := X.finiteEtale (Over.mk (𝟙 (B.obj hS)))
  have hx : B.Contains F.atIdentity.left :=
    Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact F.atIdentity.hom hS
  refine ⟨F.configurationObject Unit hx, ?_, ⟨F.represented Unit hx⟩⟩
  let e := singleIso F.atIdentity Unit
  have hi : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget S).map e.hom))
  let : IsFiniteEtale e.hom.left := IsFiniteEtale.mk
  change IsFiniteEtale (space F.atIdentity Unit).hom
  rw [← Over.w e.hom]
  infer_instance

variable {Y : CatFiberedInGroupoids.{u, u, u + 1, u + 1} (BigFppfOver B S hS)}
  (X : covers Y)

/-- The sections of the cover on objects of the base. -/
abbrev sections := X.toFamily.markings Unit

/-- The total category of the finite étale cover. -/
abbrev totalSpace := Markings.total Y (sections X)

/-- The map of categories fibred in groupoids associated to a finite étale cover. -/
abbrev projection : totalSpace X ⟶ Y := Markings.projection Y (sections X)

variable (U : BigFppfOver B S hS)
  (y : BigFppfOver B U.left.obj U.left.property ⥤ Y.val.obj) (hy : y ⋙ Y.val.p = Over.map U.hom)

include hy in
theorem represented_sections :
    ∃ V : BigFppfOver B U.left.obj U.left.property, IsFiniteEtale V.hom.hom ∧
      Nonempty (PointwiseEquiv (y.op ⋙ sections X) (yoneda.obj V)) := by
  have he : y ⋙ base Y = BigFppfOver.toScheme B U.left.obj U.left.property := by
    unfold base
    rw [← Functor.assoc, hy]
    rfl
  exact onSlice he ((Cover.restrict (base Y) y).obj X)

include hy in
/-- After every base change by a scheme the 2-fiber product is represented
by a finite étale scheme, with the equivalence taken over the test site. -/
theorem finiteEtale_fiber :
    ∃ V : BigFppfOver B U.left.obj U.left.property, IsFiniteEtale V.hom.hom ∧
      Nonempty (StacksRepresentableCFG.EquivalenceOver
        (TwoFibreProductOver.fst (Over.map U.hom) (totalSpace X).val.p
          Y.val.p y (projection X).hom.toFunctor)
        (forget (yoneda.obj V))) := by
  obtain ⟨V, hV, ⟨e⟩⟩ := represented_sections X U y hy
  exact ⟨V, hV, ⟨(reindexEquivalence (sections X) hy).trans
    (equivalenceOverOfPointwiseEquiv e)⟩⟩

theorem projection_representable :
    Stack.IsRepresentableByAlgebraicSpaces B S hS (projection X).hom := by
  refine Markings.projection_representable Y (sections X) ?_
  intro U y hy
  obtain ⟨V, _, e⟩ := represented_sections X U y hy
  exact ⟨V, e⟩

theorem totalSpace_isDM (hY : Stack.IsDeligneMumfordStack.{u, w} B S hS Y.val) :
    Stack.IsDeligneMumfordStack.{u, w} B S hS (totalSpace X).val :=
  dm_of_representable B S hS (projection X) (projection_representable X) hY

end Nyll.ModuliOfCurves.StackCovers
