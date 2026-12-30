/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.IntegralModel
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationLevels
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.PermutationModuleCount

/-!
# The finite levels of the trivial rational representation

The integral model used by the representation-sheaf functor is obtained
by a choice of stable lattice. Conjugation fixes the trivial action, so
every finite level of the rank-one model is the usual cyclic module.
-/

public section

universe u

open CategoryTheory Matrix Stacks.EtaleCohomology

namespace EtaleCohomology

variable {ℓ : ℕ} [Fact ℓ.Prime] {G : Type (u + 1)} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]

/-- All lattices in the trivial representation give the same matrix action. -/
theorem integralModel_trivial {r : ℕ} (h : Continuous (1 : G →* GL (Fin r) ℚ_[ℓ])) :
    integralModel 1 h = 1 := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  apply mapMatrix_padicInt_injective
  have e := map_integralModel 1 h g
  rw [MonoidHom.one_apply, mul_one, inv_mul_cancel] at e
  rw [MonoidHom.one_apply, Units.val_one, map_one]
  exact congrArg Units.val e

/-- The definite lattice selected by Stacks gives the usual trivial cyclic module. -/
theorem nonempty_levelModule_trivial_iso
    (h : Continuous (1 : G →* GL (Fin 1) ℚ_[ℓ])) (k : ℕ) [NeZero (ℓ ^ k)] :
    Nonempty (levelModule.{u + 1, u + 1} (integralModel 1 h)
      (continuous_integralModel 1 h) k ≅ trivialContinuousModule (G := G) (ℓ ^ k)) := by
  let A := ZMod (ℓ ^ k)
  let e : (Fin 1 → A) ≃ₗ[A] A := {
    toFun x := x 0
    invFun a := fun _ => a
    left_inv x := funext fun i => congrArg x (Subsingleton.elim 0 i)
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  let E : ULift.{u + 1} (Fin 1 → A) ≃ₗ[A] ULift.{u + 1} A :=
    (levelULiftEquiv.{u + 1} (ℓ := ℓ) (r := 1) k).trans
    (e.trans ULift.moduleEquiv.symm)
  refine ⟨finiteTypeContinuousModuleIsoMk _ E ?_⟩
  intro g
  change ∀ x : ULift.{u + 1} (Fin 1 → ZMod (ℓ ^ k)),
    E (levelULiftRepresentation (integralModel 1 h) k g x) = E x
  intro x
  apply congrArg E
  apply ULift.down_injective
  rw [levelULiftRepresentation_apply_down, levelRepresentation_apply, integralModel_trivial,
    MonoidHom.one_apply, Units.val_one]
  change (PadicInt.toZModPow k).mapMatrix (1 : Matrix (Fin 1) (Fin 1) ℤ_[ℓ]) *ᵥ _ = _
  rw [map_one, one_mulVec]

end EtaleCohomology
