/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.Fiber
public import Mathlib.CategoryTheory.SingleObj

/-!
# Recovering a finite group from finite actions

We use the one-object groupoid with composition given by reversed
multiplication. The action on every fiber gives a homomorphism from G.
Its inverse evaluates a natural automorphism on the unit of the left
regular action. This also checks the order of multiplication.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.FiniteActions

open CategoryTheory

universe u

variable (G : Type u) [Group G]

/-- Evaluate a finite action at the unique object. -/
abbrev underlying := (evaluation (SingleObj G) FintypeCat.{u}).obj (SingleObj.star G)

/-- An element acts on the underlying set of every finite G-set. -/
def act : G →* Aut (underlying G) where
  toFun g := Aut.of ((evaluation (SingleObj G) FintypeCat.{u}).mapIso
    (asIso (show SingleObj.star G ⟶ SingleObj.star G from g)))
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    apply NatTrans.ext
    funext X
    exact X.map_id (SingleObj.star G)
  map_mul' g h := by
    apply Aut.ext
    apply Iso.ext
    apply NatTrans.ext
    funext X
    exact X.map_comp (show SingleObj.star G ⟶ SingleObj.star G from h) g

variable [Finite G]

/-- The left regular action is itself a finite action. -/
def regular : SingleObj G ⥤ FintypeCat.{u} where
  obj _ := FintypeCat.of G
  map g := FintypeCat.homMk fun x => (g : G) * x
  map_id _ := ConcreteCategory.hom_ext _ _ (fun x => one_mul x)
  map_comp f g := ConcreteCategory.hom_ext _ _ (fun x => mul_assoc (g : G) f x)

/-- The equivariant map carrying the unit to a specified element. -/
def orbit (X : SingleObj G ⥤ FintypeCat.{u}) (x : X.obj (SingleObj.star G)) :
    regular G ⟶ X :=
  SingleObj.natTrans (FintypeCat.homMk fun g => X.map g x) (by
    intro g
    apply ConcreteCategory.hom_ext
    intro a
    exact ConcreteCategory.congr_hom (X.map_comp a g) x)

/-- Evaluation of a natural automorphism on the unit of the regular action. -/
def atOne (σ : Aut (underlying G)) : G :=
  σ.asIso.hom.app (regular G) (1 : G)

theorem atOne_act (g : G) : atOne G (act G g) = g := mul_one g

theorem act_atOne (σ : Aut (underlying G)) : act G (atOne G σ) = σ := by
  apply Aut.ext
  apply Iso.ext
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.hom_ext
  intro x
  have h := ConcreteCategory.congr_hom (σ.asIso.hom.naturality (orbit G X x)) (1 : G)
  change σ.asIso.hom.app X (X.map (𝟙 (SingleObj.star G)) x) = X.map (atOne G σ) x at h
  rw [X.map_id] at h
  exact h.symm

/-- The canonical topological isomorphism, for the discrete topology on the finite group. -/
def groupEquiv [TopologicalSpace G] [DiscreteTopology G] : G ≃ₜ* Aut (underlying G) := by
  let : Finite (Aut (underlying G)) := Finite.of_surjective (act G)
    (fun σ => ⟨atOne G σ, act_atOne G σ⟩)
  exact
    { toFun := act G
      invFun := atOne G
      left_inv := atOne_act G
      right_inv := act_atOne G
      map_mul' := map_mul (act G)
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

end Nyll.ModuliOfCurves.FiniteActions
