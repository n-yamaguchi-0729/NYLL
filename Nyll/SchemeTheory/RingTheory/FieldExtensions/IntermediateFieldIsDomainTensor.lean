/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.LinearDisjoint
public import Nyll.SchemeTheory.RingTheory.FieldExtensions.IntermediateFieldFinrankAdjoinRangeLeFinrank
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.Ext
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.SimpRw

import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Algebra.Polynomial.Coeff

/-! # Tensor domains from preservation of the degree of a cover

Detect relations in a polynomial ring before adjoining fractions. The
degree hypothesis makes the spanning family of the Stacks cover image
a basis, so evaluation embeds the full tensor product into the target.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace IntermediateField_isDomain_tensorProduct_of_finrank_le_finrank_adjoin_range

open scoped TensorProduct Polynomial
open IntermediateField

universe u

noncomputable section

namespace DBTensor

open AlgebraicCurves.Foundations.FieldTheory.Proofs
open IntermediateField_finrank_adjoin_range_le_finrank_of_transcendental.DBResdeg
  (rho_mem_adjoin adjoin_le_span_basis_image)

variable {𝔽 : Type u} [Field 𝔽] {k : Type u} [Field k] [Algebra 𝔽 k]
  {κ : Type u} [Field κ] [Algebra 𝔽 κ] [Algebra 𝔽[X] κ] [IsScalarTower 𝔽 𝔽[X] κ]
  {Ω : Type u} [Field Ω] [Algebra k Ω] [Algebra 𝔽 Ω] [IsScalarTower 𝔽 k Ω]
  (ρ : κ →ₐ[𝔽] Ω)

theorem linearIndependent_adjoin_of_transcendental {t : Ω} (htr : Transcendental k t)
    {ιa : Type*} {a : ιa → k} (ha : LinearIndependent 𝔽 a) :
    LinearIndependent ↥(Algebra.adjoin 𝔽 ({t} : Set Ω)) (fun i => algebraMap k Ω (a i)) := by
  classical
  rw [linearIndependent_iff']
  intro I r h i hi
  have lift (j : ιa) : ∃ p : 𝔽[X], Polynomial.aeval t p = (r j : Ω) := by
    change (r j : Ω) ∈ (Polynomial.aeval t : 𝔽[X] →ₐ[𝔽] Ω).range
    exact (Algebra.adjoin_singleton_eq_range_aeval 𝔽 t).le (r j).property
  choose P hp using lift
  have relation : ∑ j ∈ I, (P j).map (algebraMap 𝔽 k) * Polynomial.C (a j) = 0 := by
    apply (transcendental_iff_injective.mp htr)
    rw [map_zero, map_sum, ← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = (r j : Ω) * algebraMap k Ω (a j)
    rw [map_mul, Polynomial.aeval_map_algebraMap, Polynomial.aeval_C, hp]
  have zero : P i = 0 := by
    ext n
    rw [Polynomial.coeff_zero]
    refine linearIndependent_iff'.mp ha I (fun j => (P j).coeff n) ?_ i hi
    have hn := congrArg (Polynomial.lcoeff k n) relation
    rw [map_sum, map_zero] at hn
    simpa only [Polynomial.lcoeff_apply, Polynomial.coeff_mul_C,
      Polynomial.coeff_map, Algebra.smul_def] using hn
  apply Subtype.ext
  change (r i : Ω) = 0
  rw [← hp, zero, map_zero]

omit [IsScalarTower 𝔽 𝔽[X] κ] in
theorem linearIndependent_rho_of_transcendental
    (htr : Transcendental k (ρ (algebraMap 𝔽[X] κ Polynomial.X)))
    {ιe : Type*} (e : Module.Basis ιe 𝔽
      ↥(IntermediateField.adjoin 𝔽 ({algebraMap 𝔽[X] κ Polynomial.X} : Set κ))) :
    LinearIndependent k (fun i : ιe => ρ (e i : κ)) := by
  let x := algebraMap 𝔽[X] κ Polynomial.X
  let L := IntermediateField.adjoin 𝔽 ({ρ x} : Set Ω)
  let b := Module.Free.chooseBasis 𝔽 k
  have disjoint : L.LinearDisjoint k := by
    apply IntermediateField.LinearDisjoint.of_basis_right' b
    open IntermediateField.algebraAdjoinAdjoin in
    exact (LinearIndependent.iff_fractionRing (Algebra.adjoin 𝔽 ({ρ x} : Set Ω))
      (IntermediateField.adjoin 𝔽 ({ρ x} : Set Ω))).mp
        (linearIndependent_adjoin_of_transcendental htr b.linearIndependent)
  let F := IntermediateField.adjoin 𝔽 ({x} : Set κ)
  have maps : F ≤ L.comap ρ :=
    IntermediateField.adjoin_simple_le_iff.mpr
      (IntermediateField.subset_adjoin 𝔽 _ (Set.mem_singleton _))
  let j : F →ₐ[𝔽] L := (ρ.comp F.val).codRestrict L.toSubalgebra (fun z => maps z.property)
  exact disjoint.linearIndependent_left
    (e.linearIndependent.map' j.toLinearMap (LinearMap.ker_eq_bot.mpr j.injective))

omit [IsScalarTower 𝔽 𝔽[X] κ] in
theorem linearIndependent_rho_basis
    (hfin : FiniteDimensional ↥(IntermediateField.adjoin 𝔽 ({algebraMap 𝔽[X] κ Polynomial.X} : Set
      κ)) κ)
    (_htr : Transcendental k (ρ (algebraMap 𝔽[X] κ Polynomial.X)))
    (hdeg : Module.finrank ↥(IntermediateField.adjoin 𝔽 ({algebraMap 𝔽[X] κ Polynomial.X} : Set κ))
      κ ≤
      Module.finrank ↥(IntermediateField.adjoin k ({⟨ρ (algebraMap 𝔽[X] κ Polynomial.X),
          IntermediateField.subset_adjoin k (Set.range ρ) ⟨_, rfl⟩⟩} : Set
            ↥(IntermediateField.adjoin k (Set.range ρ))))
        ↥(IntermediateField.adjoin k (Set.range ρ)))
    {ιy : Type*} [Finite ιy]
    (y : Module.Basis ιy ↥(IntermediateField.adjoin 𝔽 ({algebraMap 𝔽[X] κ Polynomial.X} : Set κ))
      κ) :
    LinearIndependent ↥(IntermediateField.adjoin k ({ρ (algebraMap 𝔽[X] κ Polynomial.X)} : Set Ω))
      (fun j : ιy => ρ (y j)) := by
  classical
  let : Fintype ιy := Fintype.ofFinite ιy
  let E := IntermediateField.adjoin k (Set.range ρ)
  let j : κ →ₐ[𝔽] E := ρ.codRestrict (E.restrictScalars 𝔽).toSubalgebra
    (fun x => IntermediateField.subset_adjoin k (Set.range ρ) ⟨x, rfl⟩)
  let t := j (algebraMap 𝔽[X] κ Polynomial.X)
  let T := IntermediateField.adjoin k ({t} : Set E)
  have span : ⊤ ≤ Submodule.span T (Set.range (fun i => j (y i))) := by
    have cover : E ≤ (IntermediateField.adjoin k (Set.range j)).map E.val := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨x, rfl⟩
      exact ⟨j x, IntermediateField.subset_adjoin k _ ⟨x, rfl⟩, rfl⟩
    intro w _
    obtain ⟨v, hv, eq⟩ := cover w.property
    have same : v = w := Subtype.ext eq
    exact same ▸ adjoin_le_span_basis_image (k := k) j hfin y v hv
  have size : Fintype.card ιy = Module.finrank T E :=
    le_antisymm ((Module.finrank_eq_card_basis y).symm.le.trans hdeg)
      (IntermediateField_finrank_adjoin_range_le_finrank_of_transcendental.DBResdeg.finrank_le_card
        (k := k) ρ hfin y)
  have independent := linearIndependent_of_top_le_span_of_card_eq_finrank span size
  let σ := (IntermediateField.liftAlgEquiv T).trans
    (IntermediateField.equivOfEq (IntermediateField.lift_adjoin_simple k E t))
  exact independent.map_of_surjective_injective σ E.val.toAddMonoidHom σ.surjective
    (fun _ hz => E.val.injective (hz.trans E.val.map_zero.symm)) (fun _ _ => rfl)

omit [IsScalarTower 𝔽 𝔽[X] κ] in
theorem linearIndependent_smulTower
    (hfin : FiniteDimensional ↥(IntermediateField.adjoin 𝔽 ({algebraMap 𝔽[X] κ Polynomial.X} : Set
      κ)) κ)
    (htr : Transcendental k (ρ (algebraMap 𝔽[X] κ Polynomial.X)))
    (hdeg : Module.finrank ↥(IntermediateField.adjoin 𝔽 ({algebraMap 𝔽[X] κ Polynomial.X} : Set κ))
      κ ≤
      Module.finrank ↥(IntermediateField.adjoin k ({⟨ρ (algebraMap 𝔽[X] κ Polynomial.X),
          IntermediateField.subset_adjoin k (Set.range ρ) ⟨_, rfl⟩⟩} : Set
            ↥(IntermediateField.adjoin k (Set.range ρ))))
        ↥(IntermediateField.adjoin k (Set.range ρ)))
    {ιe : Type*} (e : Module.Basis ιe 𝔽
      ↥(IntermediateField.adjoin 𝔽 ({algebraMap 𝔽[X] κ Polynomial.X} : Set κ)))
    {ιy : Type*} [Finite ιy]
    (y : Module.Basis ιy ↥(IntermediateField.adjoin 𝔽 ({algebraMap 𝔽[X] κ Polynomial.X} : Set κ))
      κ) :
    LinearIndependent k (fun p : ιe × ιy => ρ (e p.1 • y p.2)) := by
  let T := IntermediateField.adjoin k ({ρ (algebraMap 𝔽[X] κ Polynomial.X)} : Set Ω)
  let b : ιe → T := fun i => ⟨ρ (e i : κ), rho_mem_adjoin ρ (e i)⟩
  have independent : LinearIndependent k b :=
    LinearIndependent.of_comp T.val.toLinearMap (linearIndependent_rho_of_transcendental ρ htr e)
  have prod := linearIndependent_smul independent (linearIndependent_rho_basis ρ hfin htr hdeg y)
  have products (p : ιe × ιy) : ρ (e p.1 • y p.2) = b p.1 • ρ (y p.2) :=
    map_mul ρ (e p.1 : κ) (y p.2)
  exact (funext products).symm ▸ prod

end DBTensor

open DBTensor in
theorem _root_.IntermediateField.isDomain_tensorProduct_of_finrank_le_finrank_adjoin_range
    (𝔽 : Type u) [Field 𝔽] (k : Type u) [Field k] [Algebra 𝔽 k]
    (κ : Type u) [Field κ] [Algebra 𝔽 κ] [Algebra 𝔽[X] κ] [IsScalarTower 𝔽 𝔽[X] κ]
    (hfin : FiniteDimensional ↥(IntermediateField.adjoin 𝔽 ({algebraMap 𝔽[X] κ Polynomial.X} : Set
      κ)) κ)
    (Ω : Type u) [Field Ω] [Algebra k Ω] [Algebra 𝔽 Ω] [IsScalarTower 𝔽 k Ω]
    (ρ : κ →ₐ[𝔽] Ω) (htr : Transcendental k (ρ (algebraMap 𝔽[X] κ Polynomial.X)))
    (hdeg : Module.finrank ↥(IntermediateField.adjoin 𝔽 ({algebraMap 𝔽[X] κ Polynomial.X} : Set κ))
      κ ≤
      Module.finrank ↥(IntermediateField.adjoin k ({⟨ρ (algebraMap 𝔽[X] κ Polynomial.X),
          IntermediateField.subset_adjoin k (Set.range ρ) ⟨_, rfl⟩⟩} : Set
            ↥(IntermediateField.adjoin k (Set.range ρ))))
        ↥(IntermediateField.adjoin k (Set.range ρ))) :
    IsDomain (k ⊗[𝔽] κ) := by
  let F := IntermediateField.adjoin 𝔽 ({algebraMap 𝔽[X] κ Polynomial.X} : Set κ)
  have : Module.Finite F κ := hfin
  let b := Module.Free.chooseBasis 𝔽 F
  let c := Module.finBasis F κ
  let B := (b.smulTower c).baseChange k
  let f := AlgHom.liftEquiv 𝔽 k κ Ω ρ
  have independent : LinearIndependent k (f.toLinearMap ∘ B) := by
    simpa only [Function.comp_def, B, Module.Basis.baseChange_apply, Module.Basis.smulTower_apply,
      AlgHom.toLinearMap_apply, f, AlgHom.liftEquiv_tmul, one_smul] using
      linearIndependent_smulTower ρ hfin htr hdeg b c
  have inj : Function.Injective f.toLinearMap :=
    LinearMap.injective_of_linearIndependent B.span_eq independent
  exact Function.Injective.isDomain f.toRingHom inj

end
end IntermediateField_isDomain_tensorProduct_of_finrank_le_finrank_adjoin_range
end AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
end ProofImplementation
