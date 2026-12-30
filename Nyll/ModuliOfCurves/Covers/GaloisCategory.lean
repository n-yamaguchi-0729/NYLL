/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.Complement
public import Nyll.ModuliOfCurves.Covers.Conservative
import Mathlib.Algebra.Group.Shrink
import Mathlib.Data.Fintype.Shrink

/-!
# Galois categories of cartesian covers

On a nonempty base with no nontrivial compatible clopens, every
geometric point gives a fiber functor. For the existence clause in
the definition of a Galois category we use a residue-field point
and switch the universe of finite sets.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Cover

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry PreGaloisCategory

universe u v w

variable {D : Type w} [Category.{v} D] (r : D ⥤ Scheme.{u})
  (d : D) {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ r.obj d) [IsSepClosed Ω]

instance : PreservesFiniteLimits (fiber r d ξ) := by
  let : PreservesFiniteLimits (FiniteEtale.fiber ξ) :=
    comp_preservesFiniteLimits (FiniteEtale.pullback ξ) (FiniteEtale.forgetScheme Ω)
  exact comp_preservesFiniteLimits (evaluation r d) (FiniteEtale.fiber ξ)

variable [TestConnected r]

instance : FiberFunctor (fiber r d ξ) := by
  let : (fiber r d ξ).ReflectsIsomorphisms := fiber_reflects r d ξ
  refine { preservesQuotientsByFiniteGroups := ?_ }
  intro G _ _
  let : Fintype (Shrink.{0} G) := Fintype.ofFinite _
  exact preservesColimitsOfShape_of_equiv
    (Shrink.mulEquiv : Shrink.{0} G ≃* G).toSingleObjEquiv (fiber r d ξ)

instance : GaloisCategory (Cover r) where
  hasFiberFunctor := by
    obtain ⟨a, ⟨x⟩⟩ := TestConnected.point (r := r)
    let F := fiber r a ((r.obj a).algClosedPoint x).hom
    exact ⟨F ⋙ FintypeCat.uSwitch, FiberFunctor.comp_right _⟩

end Nyll.ModuliOfCurves.Cover
