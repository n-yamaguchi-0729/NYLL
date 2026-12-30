/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.FiniteAlgebra.ProjectiveTensor

/-! # Projectivity under a change of the acting group or a scalar twist -/

public section

namespace JannsenWingberg

open Representation
open scoped MonoidAlgebra TensorProduct

/-- Projectivity over a group algebra is preserved by reindexing the acting group
along a multiplicative equivalence. -/
theorem projective_pullback_of_mulEquiv {R G H M : Type*} [CommRing R]
    [Group G] [Group H] [AddCommMonoid M] [Module R M] (ρ : Representation R G M)
    (e : H ≃* G) [Module.Projective R[G] ρ.asModule] :
    Module.Projective R[H] (Representation.asModule (ρ.comp e.toMonoidHom)) := by
  let eR := MonoidAlgebra.mapDomainRingEquiv R e
  have := RingHomInvPair.of_ringEquiv eR
  have := RingHomInvPair.of_ringEquiv_symm eR
  let ρ' : Representation R H M := ρ.comp e.toMonoidHom
  let eM : LinearEquiv (σ' := (eR.symm : R[G] →+* R[H]))
      (eR : R[H] →+* R[G]) ρ'.asModule ρ.asModule :=
    { toAddEquiv := (ρ'.asModuleEquiv.trans ρ.asModuleEquiv.symm).toAddEquiv
      map_smul' := by
        intro a x
        apply ρ.asModuleEquiv.injective
        change ρ.asModuleEquiv (ρ.asModuleEquiv.symm (ρ'.asModuleEquiv (a • x))) =
          ρ.asModuleEquiv ((MonoidAlgebra.mapDomainRingEquiv R e a) •
            ρ.asModuleEquiv.symm (ρ'.asModuleEquiv x))
        rw [LinearEquiv.apply_symm_apply, asModuleEquiv_map_smul, asModuleEquiv_map_smul,
          LinearEquiv.apply_symm_apply]
        induction a using MonoidAlgebra.induction_linear with
        | zero => simp only [map_zero, LinearMap.zero_apply]
        | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
        | single g r =>
          rw [MonoidAlgebra.mapDomainRingEquiv_single, asAlgebraHom_single, asAlgebraHom_single]
          rfl }
  exact Module.Projective.of_equiv eM.symm

/-- A linear equivalence intertwining the action up to a scalar character transfers
projectivity by tensoring the source with the inverse scalar action. -/
theorem projective_of_scalar_twisted_equiv {R G V W : Type*} [CommRing R] [Group G] [Finite G]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (ρ : Representation R G V) (σ : Representation R G W) (χ : G →* Rˣ)
    [Module.Projective R[G] ρ.asModule]
    (e : V ≃ₗ[R] W) (he : ∀ g x, e (ρ g x) = (χ g : R) • σ g (e x)) :
    Module.Projective R[G] σ.asModule := by
  let χ' := (Units.coeHom R).comp (invMonoidHom.comp χ)
  let τ : Representation R G R := (Algebra.lsmul R R R).toMonoidHom.comp χ'
  let U : (V ⊗[R] R) ≃ₗ[R] W := (TensorProduct.rid R V).trans e
  let E : (ρ.tprod τ).Equiv σ := Representation.Equiv.mk U fun g => TensorProduct.ext' fun x y => by
    change U ((ρ.tprod τ) g (x ⊗ₜ[R] y)) = σ g (U (x ⊗ₜ[R] y))
    rw [tprod_apply, TensorProduct.map_tmul]
    change e (((↑((χ g)⁻¹) : R) * y) • ρ g x) = σ g (e (y • x))
    rw [map_smul, he, map_smul, map_smul, smul_smul]
    rw [mul_right_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  let : Module.Projective R[G] (ρ.tprod τ).asModule := projective_tprod_of_free_right ρ τ
  exact projective_of_intertwining_retract E.symm.toIntertwiningMap E.toIntertwiningMap
    E.apply_symm_apply

end JannsenWingberg
