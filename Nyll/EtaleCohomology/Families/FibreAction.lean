/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.FiniteLevelScalarApproximation
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.RepresentationTheory.Invariants

/-!
# Transport of a finite-level monodromy action

Transport the additive action on a geometric fibre to NYLL's finite
level group. Linearity for the existing action of the adic integers
follows by integer approximation. Coefficient transitions need only be
additive and equivariant.
-/

@[expose] public noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory EtaleCohomology.Classical

namespace EtaleCohomology.Families

variable {G : Type v} [Group G] {T : Scheme.{u}} {ℓ : ℕ} [Fact ℓ.Prime]
    {r i : ℕ} (M : Action AddCommGrpCat.{w} G)
    (e : finiteLevelCohomology T ℓ r i ≃+ M.V)

/-- The monodromy representation over the adic integers obtained from
the additive action on the geometric fibre. -/
def fibreAction : Representation ℤ_[ℓ] G (finiteLevelCohomology T ℓ r i) where
  toFun g :=
    { toFun := fun x => e.symm ((M.ρ g).asHom (e x))
      map_add' := fun x y => by rw [map_add, map_add, map_add]
      map_smul' := fun a x => by
        change e.symm ((M.ρ g).asHom (e (a • x))) = a • e.symm ((M.ρ g).asHom (e x))
        rw [finiteLevelCohomology_smul_eq_appr, finiteLevelCohomology_smul_eq_appr,
          map_nsmul, map_nsmul, map_nsmul] }
  map_one' := by
    ext x
    change e.symm ((M.ρ 1).asHom (e x)) = x
    rw [map_one]
    exact e.symm_apply_apply x
  map_mul' := by
    intro g h
    ext x
    change e.symm ((M.ρ (g * h)).asHom (e x)) =
      e.symm ((M.ρ g).asHom (e (e.symm ((M.ρ h).asHom (e x)))))
    rw [map_mul, AddEquiv.apply_symm_apply]
    rfl

/-- The identifying map intertwines the two actions. -/
theorem fibreAction_apply (g : G) (x : finiteLevelCohomology T ℓ r i) :
    e (fibreAction M e g x) = (M.ρ g).asHom (e x) :=
  e.apply_symm_apply _

/-- Fixed vectors can be tested in the monodromy module. -/
theorem mem_fibreAction_invariants_iff (x : finiteLevelCohomology T ℓ r i) :
    x ∈ (fibreAction M e).invariants ↔ ∀ g, (M.ρ g).asHom (e x) = e x := by
  constructor
  · intro h g
    rw [← fibreAction_apply M e, h g]
  · intro h g
    exact e.injective ((fibreAction_apply M e g x).trans (h g))

/-- Every morphism of the finite modules induces a monodromy-equivariant
map on the corresponding finite cohomology groups. Both the degree and
the coefficient level may change. -/
theorem fibreAction_naturality {s j : ℕ} (N : Action AddCommGrpCat.{w} G)
    (e' : finiteLevelCohomology T ℓ s j ≃+ N.V) (a : N ⟶ M)
    (f : finiteLevelCohomology T ℓ s j → finiteLevelCohomology T ℓ r i)
    (ha : ∀ x, e (f x) = a.hom (e' x)) (g : G) (x : finiteLevelCohomology T ℓ s j) :
    fibreAction M e g (f x) = f (fibreAction N e' g x) := by
  apply e.injective
  rw [fibreAction_apply, ha, ha, fibreAction_apply]
  exact (ConcreteCategory.congr_hom (a.comm g) (e' x)).symm

end EtaleCohomology.Families
