/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.Equivalence
public import Nyll.ModuliOfCurves.Covers.Stabilizer
public import Nyll.ModuliOfCurves.Covers.Stack
public import Nyll.ModuliOfCurves.Stacks.Smooth

/-!
# Fiber groups of the moduli of smooth pointed curves

These are automorphisms of finite-set-valued fiber functors on cartesian
covers. We compute the maps given by forgetting points, including their
effect on inertia. The statements use neither a choice of atlas nor
exactness of the homotopy sequence.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves

open CategoryTheory AlgebraicGeometry StackCovers

universe u

variable (B : BigFppfSite.{u}) (hZ : B.Contains integerBase) (g : ℕ)
  {Ω : Type u} [Field Ω]

/-- Forgetting the empty tuple induces an isomorphism of fiber groups. -/
def zeroGroupEquiv (A : (Mgn B hZ g 0).val.obj)
    (z : Spec (.of Ω) ⟶ (base (Mgn B hZ g 0)).obj A) :
    Aut (fiber (Mgn B hZ g 0) A z) ≃ₜ*
      Aut (fiber (unpointed B hZ g) ((forgetAll B hZ g 0).hom.toFunctor.obj A) z) := by
  let : (forgetAll B hZ g 0).hom.toFunctor.IsEquivalence :=
    ((Curves.family (genusInclusion B hZ g)).emptyEquivalence (Fin 0)
      (unpointed B hZ g).val.p).toEquivalence.isEquivalence_functor
  exact Cover.mapEquiv (base (unpointed B hZ g)) (forgetAll B hZ g 0).hom.toFunctor A z

variable (n : ℕ) (A : (Mgn B hZ g (n + 1)).val.obj)
  (z : Spec (.of Ω) ⟶ (base (Mgn B hZ g (n + 1))).obj A)

local notation "Y" => Mgn B hZ g (n + 1)
local notation "X" => Mgn B hZ g n
local notation "j" => CatFiberedInGroupoids.homFunctor (forgetLast B hZ g n)

/-- The map on fiber groups retains the very same point of the underlying test. -/
def forgetLastHom : Aut (fiber Y A z) →ₜ* Aut (fiber X ((j).obj A) z) :=
  Cover.map (base X) j A z

/-- The two maps from the test scheme into the fiber groups form a commutative triangle. -/
theorem forgetLast_pointHom (σ : Aut (FiniteEtale.fiber z)) :
    forgetLastHom B hZ g n A z (Cover.pointHom (base Y) A z σ) =
      Cover.pointHom (base X) ((j).obj A) z σ :=
  Cover.map_pointHom (base X) j A z σ

/-- Forgetting the last label injects the group of vertical automorphisms. -/
theorem forgetLast_stabilizer_injective :
    Function.Injective (Cover.mapVertical (base X) j A) :=
  Cover.retain_injective (base (unpointed B hZ g)) A
    ((Curves.family (genusInclusion B hZ g)).select Fin.castSuccEmb)

/-- Inertia of a marked curve maps to inertia of the curve with one fewer label. -/
theorem forgetLast_inertia (a : Cover.vertical (base Y) A) :
    forgetLastHom B hZ g n A z (Cover.inertia (base Y) A z a) =
      Cover.inertia (base X) ((j).obj A) z (Cover.mapVertical (base X) j A a) :=
  Cover.map_inertia (base X) j A z a

/-- Forgetting the labels in two steps gives exactly the same homomorphism. -/
theorem forgetLastHom_forgetAll (σ : Aut (fiber Y A z)) :
    Cover.map (base (unpointed B hZ g)) (forgetAll B hZ g n).hom.toFunctor ((j).obj A) z
      (forgetLastHom B hZ g n A z σ) =
    Cover.map (base (unpointed B hZ g)) (forgetAll B hZ g (n + 1)).hom.toFunctor A z σ :=
  (Cover.map_comp (base (unpointed B hZ g)) (forgetAll B hZ g n).hom.toFunctor j A z σ).symm

end Nyll.ModuliOfCurves
