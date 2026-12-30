/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.FiniteActions
public import Nyll.ModuliOfCurves.Covers.Groupoid
public import Nyll.ModuliOfCurves.Covers.Inertia

/-!
# Monodromy of equivariant covers of a simply connected test category

If the fiber functor is an equivalence with finite sets, equivariant
covers are finite actions and the inertia of the one-object groupoid
accounts for the entire fiber group.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.FiniteActions

open CategoryTheory AlgebraicGeometry

universe u v w

variable (G : Type u) [Group G]
  {D : Type w} [Category.{v} D] (r : D ⥤ Scheme.{u}) (d : D)
  {Ω : Type u} [Field Ω] (z : Spec (.of Ω) ⟶ r.obj d)

/-- Project to the test scheme, ignoring the group arrow. -/
abbrev test := CategoryTheory.Prod.snd (SingleObj G) D ⋙ r

/-- Evaluate each equivariant cover in the chosen fiber, with its action. -/
def fiberAction : Cover (test G r) ⥤ SingleObj G ⥤ FintypeCat.{u} :=
  Cover.split r (SingleObj G) ⋙
    (Functor.whiskeringRight (SingleObj G) (Cover r) FintypeCat).obj (Cover.fiber r d z)

theorem fiberAction_underlying :
    fiberAction G r d z ⋙ underlying G =
      Cover.fiber (test G r) (SingleObj.star G, d) z := rfl

variable [(Cover.fiber r d z).IsEquivalence]

instance fiberAction_isEquivalence : (fiberAction G r d z).IsEquivalence := by
  unfold fiberAction
  infer_instance

local notation "s" => (SingleObj.star G, d)

/-- For a finite group this computes the entire group with its topology. -/
def equivariantGroup [Finite G] [TopologicalSpace G] [DiscreteTopology G] :
    G ≃ₜ* Aut (Cover.fiber (test G r) s z) :=
  (groupEquiv G).trans (PreGaloisCategory.autEquivOfCompIsoOfEquivalence
    (fiberAction G r d z) (Iso.refl _))

/-- The automorphism induced by the group at the chosen test. -/
def stabilizer (g : G) : Cover.vertical (test G r) s := by
  let i := (asIso (show SingleObj.star G ⟶ SingleObj.star G from g)).prod (Iso.refl d)
  refine ⟨Aut.of i, ?_⟩
  change (test G r).mapAut s (Aut.of i) = 1
  apply Aut.ext
  apply Iso.ext
  exact r.map_id d

/-- Under this identification, the element g acts by its vertical automorphism. -/
theorem equivariantGroup_inertia [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    (g : G) :
    equivariantGroup G r d z g =
      Cover.inertia (test G r) s z (stabilizer G r d g) := by
  apply Aut.ext
  apply Iso.ext
  apply NatTrans.ext
  funext X
  change 𝟙 _ ≫ (act G g).asIso.hom.app ((fiberAction G r d z).obj X) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]
  rfl

end Nyll.ModuliOfCurves.FiniteActions
