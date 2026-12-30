/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjTwistDatum

/-! # A generator of the twist over a coordinate chart -/

@[expose] public section

namespace AlgebraicGeometry.ProjSpace

open AlgebraicGeometry.Scheme.Modules.GlueOfCocycle (rO rO_rO rO_bijective_of_le_le)

open CategoryTheory

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

theorem exists_linearEquiv_twistObj_of_le_pullbackChart
    {A : Type u} [CommRing A] {N : ℕ} {X : Scheme.{u}}
    (π : X ⟶ Spec (.of A)) (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))
    (m : ℕ) {i : Fin (N + 1)} {W : X.Opens} (hW : W ≤ ProjSpace.pullbackChart φ i) :
    ∃ e : ProjSpace.twistObj π φ m W ≃ₗ[Γ(X, W)] Γ(X, W),
      (∀ g : ProjSpace.twistObj π φ m W,
        rO (inf_le_left : W ⊓ ProjSpace.pullbackChart φ i ≤ W) (e g) = g.val i) ∧
      (∀ (a : Γ(X, W)) (j : Fin (N + 1)),
        (e.symm a).val j =
          rO (inf_le_right : W ⊓ ProjSpace.pullbackChart φ j ≤
            ProjSpace.pullbackChart φ j)
              (ProjSpace.frameUnit φ j i) ^ m *
            rO (inf_le_left : W ⊓ ProjSpace.pullbackChart φ j ≤ W) a) :=
by
  let t : twistObj π φ m W :=
    ⟨fun j => rO inf_le_right (frameUnit φ j i) ^ m, by
      intro j l
      have h : (W ⊓ pullbackChart φ j) ⊓ pullbackChart φ l ≤ pullbackOverlap φ j l := by
        rw [pullbackOverlap_eq_inf]
        exact le_inf (inf_le_left.trans inf_le_right) inf_le_right
      have e := congrArg (fun a => rO h a ^ m) (frameUnit_cocycle φ j l i).symm
      simpa only [map_pow, map_mul, mul_pow, rO_rO] using e⟩
  let L := LinearMap.toSpanSingleton Γ(X, W) (twistObj π φ m W) t
  have coord (a : Γ(X, W)) (j : Fin (N + 1)) :
      (L a).val j =
        rO inf_le_right (frameUnit φ j i) ^ m * rO inf_le_left a := by
    change (a • t).val j = _
    rw [twistObj.smul_val, mul_comm]
  have norm (a : Γ(X, W)) : (L a).val i = rO inf_le_left a := by
    rw [coord, frameUnit_self, map_one, one_pow, one_mul]
  have bij : Function.Bijective L := by
    constructor
    · intro a b eq
      apply (rO_bijective_of_le_le
        (inf_le_left : W ⊓ pullbackChart φ i ≤ W) (le_inf le_rfl hW)).injective
      rw [← norm, ← norm, eq]
    · intro g
      refine ⟨rO (le_inf le_rfl hW) (g.val i), ?_⟩
      apply twistObj.ext
      funext j
      rw [coord, rO_rO]
      apply (rO_bijective_of_le_le
        (inf_le_left : (W ⊓ pullbackChart φ j) ⊓ pullbackChart φ i ≤ W ⊓ pullbackChart φ j)
        (le_inf le_rfl (inf_le_left.trans hW))).injective
      rw [map_mul, map_pow, rO_rO, rO_rO]
      exact (g.compat j i).symm
  let e := LinearEquiv.ofBijective L bij
  refine ⟨e.symm, fun g => ?_, coord⟩
  exact (norm (e.symm g)).symm.trans (congrArg (fun y => y.val i) (e.apply_symm_apply g))

end AlgebraicGeometry.ProjSpace
