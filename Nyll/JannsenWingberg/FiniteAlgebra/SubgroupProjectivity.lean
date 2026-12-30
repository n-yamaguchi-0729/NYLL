/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.GroupTheory.Index
public import Mathlib.RepresentationTheory.Equiv
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.RepresentationTheory.Invariants

/-! # Projectivity over a subgroup of invertible index -/

public section

namespace JannsenWingberg

open Representation
open scoped BigOperators MonoidAlgebra

variable {R G V W : Type*} [CommRing R] [Group G]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- A section equivariant for a subgroup of invertible finite index can be averaged over the
left cosets to give a section equivariant for the whole group. -/
theorem exists_intertwiningSection_of_isUnit_index (H : Subgroup G) [H.FiniteIndex]
    (hIndex : IsUnit (H.index : R)) {ρ : Representation R G V} {σ : Representation R G W}
    (r : σ.IntertwiningMap ρ)
    (s : IntertwiningMap (ρ.comp H.subtype) (σ.comp H.subtype))
    (hs : ∀ v, r (s v) = v) : ∃ t : ρ.IntertwiningMap σ, ∀ v, r (t v) = v := by
  classical
  let := Fintype.ofFinite (G ⧸ H)
  obtain ⟨u, hu⟩ := hIndex
  let c := linHom ρ σ
  have hfix (h : H) : c (h : G) s.toLinearMap = s.toLinearMap :=
    (mem_linHom_invariants_iff_isIntertwining s.toLinearMap).mpr
      ⟨IntertwiningMap.isIntertwining _ _ s⟩ h
  let conjugate : (G ⧸ H) → V →ₗ[R] W :=
    Quotient.lift (fun g => c g s.toLinearMap) fun x y hxy => by
      let h : H := ⟨x⁻¹ * y, QuotientGroup.leftRel_apply.mp hxy⟩
      have hy : y = x * (h : G) := (mul_inv_cancel_left x y).symm
      rw [hy, map_mul, mul_apply_eq_comp, hfix]
  have htranslate (g : G) (q : G ⧸ H) : c g (conjugate q) = conjugate (g • q) := by
    induction q using Quotient.inductionOn with
    | _ x =>
      change c g (c x s.toLinearMap) = c (g * x) s.toLinearMap
      rw [map_mul, mul_apply_eq_comp]
  have hsection (q : G ⧸ H) (v : V) : r (conjugate q v) = v := by
    induction q using Quotient.inductionOn with
    | _ x =>
      change r (σ x (s (ρ x⁻¹ v))) = v
      rw [IntertwiningMap.isIntertwining _ _ r, hs, ← mul_apply_eq_comp, ← map_mul,
        mul_inv_cancel, map_one, one_apply_eq_self]
  let average : V →ₗ[R] W := (↑u⁻¹ : R) • ∑ q : G ⧸ H, conjugate q
  have hfixed : average ∈ c.invariants := by
    intro g
    change c g ((↑u⁻¹ : R) • ∑ q, conjugate q) = (↑u⁻¹ : R) • ∑ q, conjugate q
    rw [map_smul, map_sum]
    simp_rw [htranslate]
    have hsum : (∑ q : G ⧸ H, conjugate (g • q)) = ∑ q, conjugate q :=
      Function.Bijective.sum_comp (MulAction.toPerm g).bijective conjugate
    rw [hsum]
  refine ⟨invariantsEquivIntertwiningMap ρ σ ⟨average, hfixed⟩, fun v => ?_⟩
  have hsum : r ((∑ q : G ⧸ H, conjugate q) v) = (Fintype.card (G ⧸ H) : R) • v := by
    rw [LinearMap.sum_apply, map_sum]
    simp only [hsection, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul R]
  change r ((↑u⁻¹ : R) • ((∑ q : G ⧸ H, conjugate q) v)) = v
  rw [map_smul, hsum, ← Nat.card_eq_fintype_card, ← H.index_eq_card, smul_smul, ← hu,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- If the restriction of a representation to a subgroup of invertible finite index is
projective over the subgroup algebra, then it is projective over the whole group algebra. -/
theorem projective_of_isUnit_index (H : Subgroup G) [H.FiniteIndex]
    (hIndex : IsUnit (H.index : R)) (ρ : Representation R G V)
    [Module.Projective R[H] (Representation.asModule (ρ.comp H.subtype))] :
    Module.Projective R[G] ρ.asModule := by
  let τ := free R G V
  let r : τ.IntertwiningMap ρ := freeLift ρ (id : V → V)
  let rH : IntertwiningMap (τ.comp H.subtype) (ρ.comp H.subtype) :=
    r.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _
      (fun h v => IntertwiningMap.isIntertwining _ _ r (h : G) v)
  let f := IntertwiningMap.equivLinearMapAsModule (τ.comp H.subtype) (ρ.comp H.subtype) rH
  have hf : Function.Surjective f := by
    intro v
    let x := Representation.asModuleEquiv (ρ.comp H.subtype) v
    refine ⟨Finsupp.single x (MonoidAlgebra.single 1 1), ?_⟩
    change freeLift ρ (id : V → V) (Finsupp.single x (MonoidAlgebra.single 1 1)) = x
    rw [freeLift_single_single, map_one, one_apply_eq_self, one_smul]
    rfl
  obtain ⟨s₀, hs₀⟩ := Module.projective_lifting_property f LinearMap.id hf
  let s := (IntertwiningMap.equivLinearMapAsModule (ρ.comp H.subtype) (τ.comp H.subtype)).symm s₀
  have hs (v : V) : r (s v) = v := DFunLike.congr_fun hs₀ v
  obtain ⟨t, ht⟩ := exists_intertwiningSection_of_isUnit_index H hIndex r s hs
  let t₀ := IntertwiningMap.equivLinearMapAsModule ρ τ t
  let r₀ := IntertwiningMap.equivLinearMapAsModule τ ρ r
  have : Module.Projective R[G] τ.asModule := Module.Projective.of_basis (freeAsModuleBasis R G V)
  exact Module.Projective.of_split t₀ r₀ (LinearMap.ext ht)

end JannsenWingberg
