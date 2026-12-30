/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Mathlib.RingTheory.Valuation.LocalSubring

import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Nontrivial
import Mathlib.Data.Fintype.EquivFin
import Nyll.ValuedFieldTheory.Valuation.Subring.Nonunits

/-!
# Extending a place after a linearly disjoint enlargement of constants

Embed the tensor product of the valuation ring and the new constant field
into the common field. Its reduction modulo the original maximal ideal
maps to a nonzero tensor product of fields. A valuation centred on this
kernel contains the constants and induces the original valuation ring.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.Place_exists_forall_mem_iff_adjoin_sup_of_linearDisjoint

open AlgebraicCurve IsLocalRing

open scoped TensorProduct

private theorem dominate {k L F : Type} [Field k] [Field L] [Field F]
    [Algebra k L] [Algebra L F] [Algebra k F] [IsScalarTower k L F]
    (R : Type) [CommRing R] [IsLocalRing R] [Algebra k R] [Algebra R F] [IsScalarTower k R F]
    (indep : ∀ n (c : Fin n → L), LinearIndependent k c → ∀ a : Fin n → R,
      ∑ i, algebraMap L F (c i) * algebraMap R F (a i) = 0 → ∀ i, a i = 0) :
    ∃ O : ValuationSubring F, (∀ x : L, algebraMap L F x ∈ O) ∧
      (∀ a : R, algebraMap R F a ∈ O) ∧
      ∀ a ∈ maximalIdeal R, algebraMap R F a ∈ O.nonunits := by
  classical
  let j : R ⊗[k] L →ₐ[R] F := AlgHom.liftEquiv k R L F (IsScalarTower.toAlgHom k L F)
  let b := Module.Free.chooseBasis k L
  have inj : Function.Injective j := by
    change Function.Injective j.toLinearMap
    apply LinearMap.injective_of_linearIndependent (b.baseChange R).span_eq
    rw [linearIndependent_iff_linearIndepOn_finset]
    intro t
    let e := (Fintype.equivFin t).symm
    apply (linearIndependent_equiv e).mp
    rw [Fintype.linearIndependent_iff]
    intro a rel
    refine indep _ (fun i => b (e i).val)
      (b.linearIndependent.comp _ (Subtype.val_injective.comp e.injective)) a ?_
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) rel
    simp only [Function.comp_apply, Module.Basis.baseChange_apply, AlgHom.toLinearMap_apply,
      j, AlgHom.liftEquiv_tmul, IsScalarTower.coe_toAlgHom', Algebra.smul_def, map_one, one_mul]
    exact mul_comm _ _
  let e := AlgEquiv.ofInjective j inj
  let κ := ResidueField R
  have : Nontrivial (κ ⊗[k] L) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain k κ L
      (algebraMap k κ).injective (algebraMap k L).injective
  let reduce : R ⊗[k] L →ₐ[k] κ ⊗[k] L :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R κ) (AlgHom.id k L)
  let φ := reduce.toRingHom.comp e.symm.toRingEquiv.toRingHom
  obtain ⟨O, contains, kernel⟩ := Ideal.image_subset_nonunits_valuationSubring
    (A := j.range.toSubring) (RingHom.ker φ) (RingHom.ker_ne_top φ)
  have constants (x : L) : algebraMap L F x ∈ O := by
    apply contains
    refine ⟨(1 : R) ⊗ₜ[k] x, ?_⟩
    change j ((1 : R) ⊗ₜ[k] x) = _
    simp only [j, AlgHom.liftEquiv_tmul, one_smul, IsScalarTower.coe_toAlgHom']
  refine ⟨O, constants, fun a => contains (j.range.algebraMap_mem a), fun a ha => ?_⟩
  let t := a ⊗ₜ[k] (1 : L)
  have eq : j t = algebraMap R F a := by
    unfold t j
    rw [AlgHom.liftEquiv_tmul, map_one, Algebra.smul_def, mul_one]
  refine kernel ⟨e t, ?_, eq⟩
  change reduce (e.symm (e t)) = 0
  rw [e.symm_apply_apply]
  unfold t reduce
  rw [Algebra.TensorProduct.map_tmul]
  change residue R a ⊗ₜ[k] (1 : L) = 0
  rw [(residue_eq_zero_iff a).mpr ha, TensorProduct.zero_tmul]

theorem _root_.AlgebraicCurve.Place.exists_forall_mem_iff_adjoin_sup_of_linearDisjoint
    {k₀ L F : Type} [Field k₀] [Field L] [Field F] [Algebra k₀ L] [Algebra k₀ F] [Algebra L F]
      [IsScalarTower k₀ L F]
    (F₀ : IntermediateField k₀ F) (K₁ : IntermediateField k₀ L)
    (_hgen : IntermediateField.adjoin k₀ (Set.range (algebraMap L F)) ⊔ F₀ = ⊤)
    (hld : ∀ (n : ℕ) (c : Fin n → L) (a : Fin n → F), (∀ i, a i ∈ IntermediateField.adjoin k₀
      (⇑(algebraMap L F) '' (↑K₁ : Set L)) ⊔ F₀) →
      LinearIndependent ↥K₁ c → ∑ i, algebraMap L F (c i) * a i = 0 → ∀ i, a i = 0)
    (hdvr : ∀ O : ValuationSubring F, (∀ x : L, algebraMap L F x ∈ O) → O ≠ ⊤ →
      IsPrincipalIdealRing ↥O)
    (V₁ : ValuationSubring ↥(IntermediateField.adjoin k₀ (⇑(algebraMap L F) '' (↑K₁ : Set L)) ⊔ F₀))
    (hK₁V : ∀ (x : ↥K₁) (hx : algebraMap L F (x : L) ∈ IntermediateField.adjoin k₀ (⇑(algebraMap L
      F) '' (↑K₁ : Set L)) ⊔ F₀),
      (⟨algebraMap L F (x : L), hx⟩ : ↥(IntermediateField.adjoin k₀ (⇑(algebraMap L F) '' (↑K₁ :
        Set L)) ⊔ F₀)) ∈ V₁)
    (hV₁ : V₁ ≠ ⊤) :
    ∃ P : Place L F, ∀ f : ↥(IntermediateField.adjoin k₀ (⇑(algebraMap L F) '' (↑K₁ : Set L)) ⊔
      F₀), (f : F) ∈ P.toValuationSubring ↔ f ∈ V₁ := by
  let D := IntermediateField.adjoin k₀ ((algebraMap L F) '' (K₁ : Set L)) ⊔ F₀
  have inside (a : K₁) : algebraMap L F (a : L) ∈ D :=
    (show IntermediateField.adjoin k₀ ((algebraMap L F) '' (K₁ : Set L)) ≤ D from
      le_sup_left) (IntermediateField.subset_adjoin _ _ ⟨_, a.property, rfl⟩)
  let : Algebra K₁ F := ((algebraMap L F).comp (algebraMap K₁ L)).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := K₁) (S := L) (A := F) fun _ => rfl
  let : Algebra K₁ D := ((algebraMap K₁ F).codRestrict D.toSubring inside).toAlgebra
  let : Algebra K₁ V₁ := ((algebraMap K₁ D).codRestrict V₁.toSubring
    fun a => hK₁V a (inside a)).toAlgebra
  let : Algebra V₁ F := ((algebraMap D F).comp (algebraMap V₁ D)).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := K₁) (S := V₁) (A := F) fun _ => rfl
  have indep (n : ℕ) (c : Fin n → L) (hc : LinearIndependent K₁ c) (a : Fin n → V₁)
      (rel : ∑ i, algebraMap L F (c i) * algebraMap V₁ F (a i) = 0) : ∀ i, a i = 0 := by
    have vanish := hld n c (fun i => algebraMap V₁ F (a i))
      (fun i => (show D from (a i : D)).property) hc rel
    exact fun i => Subtype.ext (Subtype.ext (vanish i))
  obtain ⟨O, constants, localRing, closed⟩ := dominate (k := K₁) (L := L) (F := F) V₁ indep
  have restrict (x : D) : (x : F) ∈ O ↔ x ∈ V₁ := by
    refine ⟨fun hx => ?_, fun h => localRing ⟨x, h⟩⟩
    by_contra outside
    have nz : x ≠ 0 := fun eq => outside (eq.symm ▸ zero_mem _)
    have nonunit : x⁻¹ ∈ V₁.nonunits :=
      V₁.mem_nonunits_iff_or.mpr (.inr (by rwa [inv_inv]))
    let y : V₁ := ⟨x⁻¹, V₁.nonunits_subset nonunit⟩
    have small := closed y ((ValuationSubring.coe_mem_nonunits_iff (a := y)).mp nonunit)
    change (x : F)⁻¹ ∈ O.nonunits at small
    exact (O.mem_nonunits_iff_or.mp small).elim
      (inv_ne_zero (fun h => nz (Subtype.ext h))) (fun h => h (by rwa [inv_inv]))
  have proper : O ≠ ⊤ := fun full => hV₁ (top_unique fun x _ =>
    (restrict x).mp (by rw [full]; exact ValuationSubring.mem_top _))
  exact ⟨⟨O, constants, proper, hdvr O constants proper⟩, restrict⟩
end AlgebraicCurves.Places.Proofs.Place_exists_forall_mem_iff_adjoin_sup_of_linearDisjoint
end ProofImplementation
