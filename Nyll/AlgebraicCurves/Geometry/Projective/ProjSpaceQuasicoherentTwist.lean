/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Tactic.Choose
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjTwistDatum
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafCoherence
import StacksFrontier.AlgebraicGeometry.Schemes.ZariskiAndSeparation.Separated

/-! # Quasicoherence of the twist by finite descent of equalities -/

@[expose] public section

open AlgebraicGeometry.Scheme.Modules.GlueOfCocycle (rO rO_rO)

universe u

open CategoryTheory
open Filter

namespace AlgebraicGeometry.ProjSpace

open OModulePresheaf

attribute [local instance] MvPolynomial.gradedAlgebra

variable {A : Type u} [CommRing A] {N : ℕ} {X : Scheme.{u}}
    (π : X ⟶ Spec (.of A)) [IsSeparated π]
    (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)) [IsAffineHom φ]

private theorem chartQC (i : Fin (N + 1)) :
    ((OModulePresheaf.unit π).restrOpen (pullbackChart φ i)).IsQuasicoherent :=
  isQuasicoherent_restrOpen _ (fun U =>
    AlgebraicGeometry.isAffineOpen_inf_of_isSeparated π U.property
      (isAffineOpen_pullbackChart φ i)) (isQuasicoherent_unit π)

private theorem overlapQC (i j : Fin (N + 1)) :
    (((OModulePresheaf.unit π).restrOpen (pullbackChart φ j)).restrOpen
      (pullbackChart φ i)).IsQuasicoherent :=
  isQuasicoherent_restrOpen _ (fun U =>
    AlgebraicGeometry.isAffineOpen_inf_of_isSeparated π U.property
      (isAffineOpen_pullbackChart φ i)) (chartQC π φ j)

theorem isQuasicoherent_twist (m : ℕ) : (twist π φ m).IsQuasicoherent := by
  intro U f
  let h := X.basicOpen_le f
  constructor
  · intro x
    obtain ⟨n, lifts⟩ := (Filter.eventually_all.mpr fun i =>
      eventually_lifts (chartQC π φ i) U f (x.val i)).exists
    choose a ha using lifts
    change ∀ i, Γ(X, U.val ⊓ pullbackChart φ i) at a
    let b : twistObj π φ m (X.basicOpen f) :=
      rO h (f ^ n) • (x : twistObj π φ m (X.basicOpen f))
    have lift (i : Fin (N + 1)) :
        rO (inf_le_inf_right (pullbackChart φ i) h) (a i) = b.val i := ha i
    have agree (i j : Fin (N + 1)) :
        ∀ᶠ k : ℕ in Filter.atTop,
          rO (inf_le_left : (U.val ⊓ pullbackChart φ i) ⊓ pullbackChart φ j ≤
            U.val ⊓ pullbackChart φ i)
            (rO inf_le_left (f ^ k) * a i) =
          rO (inf_le_left.trans inf_le_right) (frameUnit φ i j) ^ m *
            rO (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
              (rO inf_le_left (f ^ k) * a j) := by
      let V := (U.val ⊓ pullbackChart φ i) ⊓ pullbackChart φ j
      let r : Γ(X, V) := rO inf_le_left (a i)
      let s : Γ(X, V) := rO (inf_le_left.trans inf_le_right) (frameUnit φ i j) ^ m *
        rO (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (a j)
      have eq : rO (inf_le_inf_right (pullbackChart φ j)
          (inf_le_inf_right (pullbackChart φ i) h)) (r - s) = 0 := by
        have e := b.compat i j
        rw [← lift i, ← lift j] at e
        simp only [r, s, map_sub, map_mul, map_pow, rO_rO, sub_eq_zero] at e ⊢
        simpa only [rO_rO] using! e
      refine (eventually_killed (overlapQC π φ i j) U f (r - s) eq).mono fun k hk => ?_
      change rO (inf_le_left : V ≤ U.val ⊓ pullbackChart φ i) (rO inf_le_left (f ^ k)) * (r - s) =
        0 at hk
      rw [mul_sub, sub_eq_zero] at hk
      simp only [r, s, map_mul, rO_rO] at hk ⊢
      rw [mul_left_comm (rO _ (frameUnit φ i j) ^ m)]
      exact hk
    obtain ⟨k, glue⟩ := (Filter.eventually_all.mpr fun i =>
      Filter.eventually_all.mpr (agree i)).exists
    let y : twistObj π φ m U.val := ⟨fun i => rO inf_le_left (f ^ k) * a i, glue⟩
    refine ⟨k + n, y, twistObj.ext (funext fun i => ?_)⟩
    erw [twist_res_val, pow_add, map_mul _ (f ^ k) (f ^ n), mul_smul, twist_smul_val]
    change rO (inf_le_inf_right (pullbackChart φ i) h) (rO inf_le_left (f ^ k) * a i) =
      rO inf_le_left (rO h (f ^ k)) * b.val i
    rw [map_mul, lift, rO_rO, rO_rO]
  · intro y hy
    obtain ⟨k, kill⟩ := (Filter.eventually_all.mpr fun i =>
      eventually_killed (chartQC π φ i) U f (y.val i)
        (congrArg (fun t : twistObj π φ m (X.basicOpen f) => t.val i) hy)).exists
    exact ⟨k, twistObj.ext (funext kill)⟩

end AlgebraicGeometry.ProjSpace
