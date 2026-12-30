/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Frobenius.MatrixAction
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.DirectSumBlockForm
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Coordinates adapted to a constant subrepresentation

The basis of the middle space can be chosen to realize a prescribed
coordinate splitting for the vector spaces. The section of the quotient
used for this choice need not be equivariant.
-/

public section

open Matrix Representation Stacks.EtaleCohomology

namespace EtaleCohomology

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (D : Submodule k V)

private theorem exists_split_quotient :
    ∃ e : V ≃ₗ[k] D × (V ⧸ D), ∀ v, (e v).2 = D.mkQ v := by
  obtain ⟨C, hc⟩ := D.exists_isCompl
  let p := D.prodEquivOfIsCompl C hc
  let q := D.quotientEquivOfIsCompl C hc
  refine ⟨p.symm.trans ((LinearEquiv.refl k D).prodCongr q.symm), fun v => ?_⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := p.surjective v
  rw [LinearEquiv.trans_apply, p.symm_apply_apply]
  change D.mkQ y.val = D.mkQ (x.val + y.val)
  rw [map_add, Submodule.mkQ_apply, Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero D).mpr x.property, zero_add]

variable {a c r : ℕ} {J : Matrix (Fin r) (Fin a) k} {J' : Matrix (Fin a) (Fin r) k}
    {K : Matrix (Fin c) (Fin r) k} {K' : Matrix (Fin r) (Fin c) k}
    (hs : IsSplitting J J' K K')

include hs in
private theorem exists_split_coordinates :
    ∃ t : (Fin r → k) ≃ₗ[k] (Fin a → k) × (Fin c → k), ∀ v, (t v).2 = K *ᵥ v := by
  refine ⟨{ toLinearMap := (Matrix.toLin' J').prod (Matrix.toLin' K)
            invFun := fun y => J *ᵥ y.1 + K' *ᵥ y.2
            left_inv := ?_
            right_inv := ?_ }, fun _ => rfl⟩
  · intro y
    change J *ᵥ (J' *ᵥ y) + K' *ᵥ (K *ᵥ y) = y
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hs.sum_eq_one,
      Matrix.one_mulVec]
  · rintro ⟨x, y⟩
    change (J' *ᵥ (J *ᵥ x + K' *ᵥ y), K *ᵥ (J *ᵥ x + K' *ᵥ y)) = (x, y)
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, hs.left_inv, hs.right_inv,
      hs.comp_zero, hs.dual_comp_zero, Matrix.zero_mulVec, Matrix.one_mulVec, add_zero, zero_add]

include hs in
/-- Extend the chosen coordinates on the subspace and quotient to the
ambient space, with the quotient map given by `K`. -/
theorem exists_equiv_of_block_splitting (b : D ≃ₗ[k] Fin a → k) (d : (V ⧸ D) ≃ₗ[k] Fin c → k) :
    ∃ e : V ≃ₗ[k] Fin r → k, ∀ v, K *ᵥ e v = d (D.mkQ v) := by
  obtain ⟨p, hp⟩ := exists_split_quotient D
  obtain ⟨t, ht⟩ := exists_split_coordinates hs
  refine ⟨(p.trans (b.prodCongr d)).trans t.symm, fun v => ?_⟩
  rw [← ht, LinearEquiv.trans_apply, t.apply_symm_apply]
  exact congrArg d (hp v)

variable {G : Type*} [Group G] (ρ : Representation k G V)
    (hd : ∀ g, D ≤ D.comap (ρ g))
    (e : V ≃ₗ[k] Fin r → k) (d : (V ⧸ D) ≃ₗ[k] Fin c → k)
    (he : ∀ v, K *ᵥ e v = d (D.mkQ v))

include hs he in
/-- In these coordinates the whole first block is fixed. -/
theorem matrixAction_constant_block (hD : D ≤ ρ.invariants) (g : G) :
    (matrixAction ρ e g).val * J = J := by
  apply Matrix.ext_iff_mulVec.mpr
  intro y
  obtain ⟨v, hv⟩ := e.surjective (J *ᵥ y)
  have h : D.mkQ v = 0 := by
    apply d.injective
    rw [map_zero, ← he, hv, Matrix.mulVec_mulVec, hs.comp_zero, Matrix.zero_mulVec]
  have hfix : ρ g v = v := hD ((Submodule.Quotient.mk_eq_zero D).mp h) g
  rw [← Matrix.mulVec_mulVec, ← hv, matrixAction_apply, hfix]

include he hd in
/-- The other diagonal block is the quotient representation. -/
theorem matrixAction_quotient_block (g : G) :
    K * (matrixAction ρ e g).val = (matrixAction (ρ.quotient D hd) d g).val * K := by
  apply Matrix.ext_iff_mulVec.mpr
  intro y
  obtain ⟨v, rfl⟩ := e.surjective y
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, matrixAction_apply, he, he,
    matrixAction_apply]
  rfl

end EtaleCohomology
