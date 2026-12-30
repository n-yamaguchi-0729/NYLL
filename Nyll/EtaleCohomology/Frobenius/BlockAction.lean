/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RankinTraceFormula
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.BlockTriangularLattice

/-!
# Coinvariants in matrix coordinates

An intertwining matrix restricts to every subgroup. On the constant
part, both the quotient by the geometric action and the action of a
Frobenius lift on that quotient are trivial.
-/

@[expose] public noncomputable section

open Stacks.EtaleCohomology Representation Matrix Polynomial

namespace EtaleCohomology

variable {k Γ : Type*} [Field k] [Group Γ] (H : Subgroup Γ) {r s : ℕ}

/-- An intertwining matrix on restriction of the action to a subgroup. -/
def blockActionMap (T : Γ →* GL (Fin r) k) (U : Γ →* GL (Fin s) k)
    (J : Matrix (Fin s) (Fin r) k) (hJ : ∀ g, (U g).val * J = J * (T g).val) :
    IntertwiningMap ((matrixRepresentation T).comp H.subtype)
      ((matrixRepresentation U).comp H.subtype) where
  toLinearMap := Matrix.toLin' J
  isIntertwining' g := by
    refine LinearMap.ext fun y => ?_
    change J *ᵥ ((T g).val *ᵥ y) = (U g).val *ᵥ (J *ᵥ y)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hJ]

/-- The trivial matrix representation acts by the identity. -/
theorem trivial_matrix_apply (g : Γ) (y : Fin r → k) :
    matrixRepresentation (1 : Γ →* GL (Fin r) k) g y = y := by
  change (1 : Matrix (Fin r) (Fin r) k) *ᵥ y = _
  exact Matrix.one_mulVec y

/-- The canonical quotient gives an equivalence for a trivial action. -/
def constantCoinvariantsEquiv (r : ℕ) :
    Coinvariants ((matrixRepresentation (1 : Γ →* GL (Fin r) k)).comp H.subtype) ≃ₗ[k]
      (Fin r → k) := by
  let ρ := (matrixRepresentation (1 : Γ →* GL (Fin r) k)).comp H.subtype
  let t := Coinvariants.lift ρ LinearMap.id
    (fun g => LinearMap.ext fun y => trivial_matrix_apply g.val y)
  exact (LinearEquiv.ofBijective (Coinvariants.mk ρ)
    ⟨Function.LeftInverse.injective (g := t) (fun _ => rfl), Coinvariants.mk_surjective ρ⟩).symm

/-- A lift of Frobenius acts trivially on the constant coinvariants. -/
theorem constantCoinvariants_frobenius [H.Normal] (φ : Γ)
    (v : Coinvariants ((matrixRepresentation (1 : Γ →* GL (Fin r) k)).comp H.subtype)) :
    coinvariantsFrobenius H (1 : Γ →* GL (Fin r) k) φ v = v := by
  let ρ := (matrixRepresentation (1 : Γ →* GL (Fin r) k)).comp H.subtype
  obtain ⟨y, rfl⟩ := Coinvariants.mk_surjective ρ v
  exact congrArg (Coinvariants.mk ρ) (trivial_matrix_apply φ y)

/-- Frobenius acting by the scalar `q` on the top compactly supported
cohomology of a curve has weight two, in every rank. -/
theorem weight_two_of_scalar {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ι : k →+* ℂ) (q : ℕ) (F : Module.End k V) (h : ∀ x, F x = (q : k) • x)
    (z : ℂ) (hz : (F.charpoly.map ι).IsRoot z) :
    ‖z‖ = (q : ℝ) ^ (((0 + 2 : ℤ) : ℝ) / 2) := by
  have he : F = (0 : Module.End k V) - (-(q : k)) • 1 := by
    rw [neg_smul, sub_neg_eq_add, zero_add]
    exact LinearMap.ext h
  rw [he, LinearMap.charpoly_sub_smul, LinearMap.charpoly_zero, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_C, map_neg, map_natCast, Polynomial.IsRoot.def, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hz
  have hz' : z = (q : ℂ) := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
  rw [hz', Complex.norm_natCast]
  norm_num

end EtaleCohomology
