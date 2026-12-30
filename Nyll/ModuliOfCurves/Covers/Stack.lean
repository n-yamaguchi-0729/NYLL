/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.Transition
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentableDiagonal

/-!
# Fiber groups on a category fibered in groupoids

Covers are cartesian families of finite étale schemes on every test
object of the category. For a scheme regarded as a stack, evaluation at
its identity object recovers finite étale schemes and their fiber group.
This comparison takes place before any use of atlas descent.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves

open CategoryTheory AlgebraicGeometry

universe u v w v' w'

namespace Cover

variable {D : Type w} [Category.{v} D] {E : Type w'} [Category.{v'} E]
  {r : D ⥤ Scheme.{u}} {q : E ⥤ Scheme.{u}} (y : E ⥤ D) (h : y ⋙ r = q)
  (e : E) {Ω : Type u} [Field Ω] (z : Spec (.of Ω) ⟶ q.obj e)

/-- Transport a point across the equality of structure functors. -/
def imagePoint : Spec (.of Ω) ⟶ r.obj (y.obj e) :=
  (h.symm ▸ z : Spec (.of Ω) ⟶ (y ⋙ r).obj e)

theorem imagePoint_eq :
    imagePoint y h e z = z ≫ eqToHom (Functor.congr_obj h.symm e) := by
  subst q
  exact (Category.comp_id z).symm

/-- Restriction along a functor over schemes, with its given equality of base functors. -/
def mapOver : Aut (fiber q e z) →ₜ* Aut (fiber r (y.obj e) (imagePoint y h e z)) := by
  subst q
  exact map r y e z

end Cover

namespace StackCovers

open AlgebraicGeometry.Stack

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (Y : CatFiberedInGroupoids.{u, u, u + 1, u + 1} (BigFppfOver B S hS))

/-- The underlying scheme of each test of the stack. -/
abbrev base := Y.val.p ⋙ BigFppfOver.toScheme B S hS

/-- The category of finite étale schemes on tests with cartesian transition maps. -/
abbrev covers := Cover (base Y)

variable {Ω : Type u} [Field Ω]

/-- Fiber at a geometric point specified in a test scheme. -/
abbrev fiber (d : Y.val.obj) (z : Spec (.of Ω) ⟶ (base Y).obj d) :=
  Cover.fiber (base Y) d z

variable {Y}
  {X : CatFiberedInGroupoids.{u, u, u + 1, u + 1} (BigFppfOver B S hS)} (j : X ⟶ Y)

theorem base_eq : j.hom.toFunctor ⋙ base Y = base X :=
  congrArg (· ⋙ BigFppfOver.toScheme B S hS) j.hom.w

/-- A morphism of stacks induces a continuous homomorphism on these groups. -/
def map (d : X.val.obj) (z : Spec (.of Ω) ⟶ (base X).obj d) :
    Aut (fiber X d z) →ₜ*
      Aut (fiber Y (j.hom.toFunctor.obj d) (Cover.imagePoint _ (base_eq j) d z)) :=
  Cover.mapOver j.hom.toFunctor (base_eq j) d z

variable (U : BigFppfOver B S hS)

/-- For a representable category, evaluate at its identity test. -/
def schemeEquivalence :
    covers (schemeFibredCategory B S hS U) ≌ FiniteEtale U.left.obj :=
  Cover.evaluationEquivalence (base (schemeFibredCategory B S hS U))
    (t := Over.mk (𝟙 U)) Over.mkIdTerminal

/-- The comparison for a scheme is the map induced by its identity test. -/
def schemeGroup (z : Spec (.of Ω) ⟶ U.left.obj) :
    Aut (FiniteEtale.fiber z) ≃ₜ*
      Aut (fiber (schemeFibredCategory B S hS U) (Over.mk (𝟙 U)) z) :=
  Cover.terminalEquiv (base (schemeFibredCategory B S hS U)) (Over.mk (𝟙 U)) z
    Over.mkIdTerminal

end StackCovers

end Nyll.ModuliOfCurves
