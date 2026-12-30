/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.FiniteAlgebra.ProjectiveExteriorSquare

/-! # Projectivity of the power and exterior-square complement -/

public section

namespace JannsenWingberg

open scoped MonoidAlgebra TensorProduct

variable {R G S F : Type*} [CommRing R] [Group G]
  [AddCommGroup S] [Module R S] [AddCommGroup F] [Module R F]

/-- The product of two projective representations is projective over the group algebra. -/
theorem projective_product_representation (ρ : Representation R G S) (σ : Representation R G F)
    [Module.Projective R[G] ρ.asModule] [Module.Projective R[G] σ.asModule] :
    Module.Projective R[G] (ρ.prod σ).asModule := by
  let f := Representation.IntertwiningMap.equivLinearMapAsModule (ρ.prod σ) ρ
    (Representation.IntertwiningMap.fst R ρ σ)
  let g := Representation.IntertwiningMap.equivLinearMapAsModule (ρ.prod σ) σ
    (Representation.IntertwiningMap.snd R ρ σ)
  let fg : (ρ.prod σ).asModule →ₗ[R[G]] ρ.asModule × σ.asModule := f.prod g
  have h : Function.Bijective fg := ⟨fun _ _ he => he, fun x => ⟨x, rfl⟩⟩
  exact Module.Projective.of_equiv (LinearEquiv.ofBijective fg h).symm

/-- The power copy of the regular summand, its mixed tensors with the scalar plane, and
its exterior square form a projective representation. -/
theorem projective_powerExteriorComplement (ρ : Representation R G S)
    (σ : Representation R G F) [Finite G] [Module.Free R S] [Module.Free R F]
    [Module.Projective R[G] σ.asModule] (h2 : IsUnit (2 : R)) :
    Module.Projective R[G]
      (σ.prod ((ρ.tprod σ).prod (exteriorSquareRepresentation σ))).asModule := by
  let : Module.Projective R[G] (ρ.tprod σ).asModule := projective_tprod_of_free_left ρ σ
  let : Module.Projective R[G] (exteriorSquareRepresentation σ).asModule :=
    projective_exteriorSquare_of_isUnit_two σ h2
  let : Module.Projective R[G] ((ρ.tprod σ).prod (exteriorSquareRepresentation σ)).asModule :=
    projective_product_representation (ρ.tprod σ) (exteriorSquareRepresentation σ)
  exact projective_product_representation σ _

end JannsenWingberg
