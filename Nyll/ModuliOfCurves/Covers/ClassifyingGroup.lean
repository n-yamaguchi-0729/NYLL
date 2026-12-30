/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.ConstantStack
public import Nyll.ModuliOfCurves.Covers.Equivariant
public import Nyll.SchemeTheory.FiniteEtale.BaseChange.PullbackIdentity

/-!
# The fiber group of BG at the trivial torsor

Over a separably closed field, the fiber functor of finite étale schemes
is an equivalence with finite sets. We use the actual fppf stackification
of the constant one-object groupoid and compute the automorphisms
of its finite étale fiber functor.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.ClassifyingStack

open CategoryTheory AlgebraicGeometry

universe u

variable (B : BigFppfSite.{u}) (k : Type u) [Field k] (hk : B.Contains (Spec (.of k)))
  (G : Type u) [Group G]

local notation "S" => Spec (CommRingCat.of k)
local notation "H" => BigFppfOver.toScheme B S hk
local notation "d" => baseTest B S hk
local notation "a" => liftObject B S hk G d

/-- Covers of the base site evaluated at the separably closed field are finite sets. -/
theorem baseFiber_isEquivalence [IsSepClosed k] :
    (Cover.fiber H d (𝟙 S)).IsEquivalence := by
  let : (Cover.evaluation H d).IsEquivalence :=
    (Cover.evaluationEquivalence H (t := d) Over.mkIdTerminal).isEquivalence_functor
  let : (FiniteEtale.pullback (𝟙 S)).IsEquivalence :=
    Functor.isEquivalence_of_iso (FiniteEtale.pullbackIdIso S).symm
  let : (FiniteEtale.fiber (𝟙 S)).IsEquivalence := by
    unfold FiniteEtale.fiber
    infer_instance
  exact inferInstanceAs ((Cover.evaluation H d ⋙ FiniteEtale.fiber (𝟙 S)).IsEquivalence)

/-- Discarding the universe lift induces the expected isomorphism at the chosen test. -/
def lowerGroup {Ω : Type u} [Field Ω] (z : Spec (.of Ω) ⟶ S) :
    Aut (Cover.fiber ((large B S hk G).p ⋙ H) a z) ≃ₜ*
      Aut (Cover.fiber (FiniteActions.test G H) (SingleObj.star G, d) z) := by
  let e := BasedCategory.uliftEquivalence.{u, u + 1, u, u + 1, u + 1, 0}
    (BasedCategory.ofFunctor (trivial B S hk G))
  let y : (large B S hk G).obj ⥤ SingleObj G × BigFppfOver B S hk := e.equiv.inverse
  let : y.IsEquivalence := e.equiv.isEquivalence_inverse
  exact Cover.mapEquiv (FiniteActions.test G H) y a z

/-- The fiber of the trivial torsor over a chosen field-valued point of the base. -/
abbrev fiberAt {Ω : Type u} [Field Ω] (z : Spec (.of Ω) ⟶ S) :=
  Cover.fiber (BG B S hk G ⋙ H) (trivialObject B S hk G d) (basePoint B S hk G z)

/-- The fiber over the identity test. -/
abbrev fiber := fiberAt B k hk G (𝟙 S)

/-- Over a separably closed field the fiber group of the classifying stack of
a finite constant group is canonically isomorphic to that group. -/
def groupEquiv [IsSepClosed k] [Finite G] [TopologicalSpace G] [DiscreteTopology G] :
    G ≃ₜ* Aut (fiber B k hk G) := by
  let := baseFiber_isEquivalence B k hk
  exact ((FiniteActions.equivariantGroup G H d (𝟙 S)).trans (lowerGroup B k hk G (𝟙 S)).symm).trans
    (Cover.associatedGroup (large_fibred B S hk G) a (𝟙 S))

end Nyll.ModuliOfCurves.ClassifyingStack
