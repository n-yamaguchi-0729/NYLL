/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Support
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TensorProduct.Free
public import Nyll.SchemeTheory.Cohomology.Sheaves.CoherentBaseChange
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# The dual presentation of a two-term kernel

The functor of degree-zero cycles is represented by the cokernel of the
transpose differential. Near a point with at most one independent cycle,
a single element generates this module. Evaluation at that element then
identifies cycles with the annihilator of its relations.
-/

@[expose] public noncomputable section

universe u

open Module TensorProduct

namespace CoherentBaseChange.TwoTermComplex

variable {R : Type u} [CommRing R] (B : Type u) [CommRing B] [Algebra R B]

section Representation

variable (V : Type u) [AddCommGroup V] [Module R V] [Module.Finite R V] [Module.Free R V]

private def pair (R : Type u) [CommRing R] (B V : Type u)
    [CommRing B] [Algebra R B] [AddCommGroup V] [Module R V] [Module.Finite R V] [Module.Free R V] :
    B ⊗[R] V ≃ₗ[R] (Dual R V →ₗ[R] B) :=
  (TensorProduct.comm R B V).trans
    ((TensorProduct.congr (Module.evalEquiv R V) (LinearEquiv.refl R B)).trans
      (dualTensorHomEquiv R (Dual R V) B))

private theorem pair_pure (b : B) (v : V) (φ : Dual R V) :
    pair R B V (b ⊗ₜ[R] v) φ = φ v • b := by
  rw [pair, LinearEquiv.trans_apply, TensorProduct.comm_tmul, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, dualTensorHomEquiv_tmul]; rfl

variable (G : TwoTermComplex.{u, u} R)

/-- Module representing the kernel after arbitrary extension of scalars. -/
abbrev representingModule := Dual R G.C0 ⧸ LinearMap.range G.d.dualMap

private theorem transport (x : B ⊗[R] G.C0) (ψ : Dual R G.C1) :
    pair R B G.C1 (G.d.baseChange B x) ψ = pair R B G.C0 x (G.d.dualMap ψ) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v => rw [LinearMap.baseChange_tmul, pair_pure, pair_pure]; rfl
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

private def descent (x : G.H0 B) : G.representingModule →ₗ[R] B :=
  (LinearMap.range G.d.dualMap).liftQ (pair R B G.C0 x.val) (by
    rintro _ ⟨ψ, rfl⟩
    rw [LinearMap.mem_ker, ← transport, LinearMap.mem_ker.mp x.property, map_zero,
      LinearMap.zero_apply])

private def cycles : G.H0 B →ₗ[B] (G.representingModule →ₗ[R] B) where
  toFun := descent B G
  map_add' x y := by
    apply LinearMap.ext
    intro z
    obtain ⟨φ, rfl⟩ := (LinearMap.range G.d.dualMap).mkQ_surjective z
    exact LinearMap.congr_fun (map_add (pair R B G.C0) x.val y.val) φ
  map_smul' b x := by
    apply LinearMap.ext
    intro z
    obtain ⟨φ, rfl⟩ := (LinearMap.range G.d.dualMap).mkQ_surjective z
    change pair R B G.C0 (b • x.val) φ = b • pair R B G.C0 x.val φ
    induction x.val using TensorProduct.inductionOn with
    | tmul a v => rw [TensorProduct.smul_tmul', pair_pure, pair_pure, smul_comm]
    | add x y hx hy => simp only [smul_add, map_add, LinearMap.add_apply, hx, hy]

/-- The universal cycle equivalence uses no choice of bases for the complex. -/
private def cyclesEquiv : G.H0 B ≃ₗ[B] (G.representingModule →ₗ[R] B) := by
  let W := LinearMap.range G.d.dualMap
  apply LinearEquiv.ofBijective (cycles B G)
  constructor
  · intro x y h
    apply Subtype.ext
    apply (pair R B G.C0).injective
    exact LinearMap.ext fun φ => LinearMap.congr_fun h (W.mkQ φ)
  · intro f
    obtain ⟨x, hx⟩ := (pair R B G.C0).surjective (f.comp W.mkQ)
    have cycle : G.d.baseChange B x = 0 := by
      apply (pair R B G.C1).injective
      rw [map_zero]
      apply LinearMap.ext
      intro ψ
      have hz : W.mkQ (G.d.dualMap ψ) = 0 :=
        (Submodule.Quotient.mk_eq_zero W).mpr ⟨ψ, rfl⟩
      rw [transport, hx, LinearMap.comp_apply, hz, map_zero, LinearMap.zero_apply]
    refine ⟨⟨x, cycle⟩, LinearMap.ext fun z => ?_⟩
    obtain ⟨φ, rfl⟩ := W.mkQ_surjective z
    exact LinearMap.congr_fun hx φ

end Representation

section Generator

variable {Q : Type u} [AddCommGroup Q] [Module R Q]

/-- A functional evaluating nontrivially on a chosen vector determines all
functionals in fibre dimension one. -/
private theorem separating [Module.Finite R Q] (K : Type u) [Field K] [Algebra R K]
    (dim : finrank K (Q →ₗ[R] K) ≤ 1) :
    ∃ x : Q, ∀ f : Q →ₗ[R] K, f x = 0 → f = 0 := by
  by_cases all : ∀ f : Q →ₗ[R] K, f = 0
  · exact ⟨0, fun f _ => all f⟩
  obtain ⟨f, hf⟩ := not_forall.mp all
  obtain ⟨x, hx⟩ := not_forall.mp (show ¬ ∀ x, f x = 0 from fun h => hf (LinearMap.ext h))
  have : Module.Finite K (Q →ₗ[R] K) :=
    Module.Finite.equiv (LinearMap.liftBaseChangeEquiv K :
      (Q →ₗ[R] K) ≃ₗ[K] Dual K (K ⊗[R] Q)).symm
  have : Nontrivial (Q →ₗ[R] K) := ⟨f, 0, hf⟩
  have one : finrank K (Q →ₗ[R] K) = 1 := le_antisymm dim Module.finrank_pos
  refine ⟨x, fun g hg => ?_⟩
  obtain ⟨a, rfl⟩ := exists_smul_eq_of_finrank_eq_one one hf g
  change a * f x = 0 at hg
  rw [(mul_eq_zero.mp hg).resolve_right hx, zero_smul]

private theorem cyclicAt [Module.Finite R Q] (p : PrimeSpectrum R)
    (dim : finrank p.asIdeal.ResidueField (Q →ₗ[R] p.asIdeal.ResidueField) ≤ 1) :
    ∃ (x : Q) (h : R), h ∉ p.asIdeal ∧ ∀ y : Q, ∃ r : R, r • x = h • y := by
  let K := p.asIdeal.ResidueField
  obtain ⟨x, test⟩ := separating K dim
  let U := Submodule.span R ({x} : Set Q)
  have : Subsingleton ((Q ⧸ U) →ₗ[R] K) := by
    apply subsingleton_of_forall_eq 0
    intro f
    have hx : U.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero U).mpr
      (Submodule.mem_span_singleton_self x)
    have zero := test (f.comp U.mkQ) (by rw [LinearMap.comp_apply, hx, map_zero])
    apply LinearMap.ext
    intro z
    obtain ⟨y, rfl⟩ := U.mkQ_surjective z
    exact LinearMap.congr_fun zero y
  have hd : Subsingleton (Dual K (K ⊗[R] (Q ⧸ U))) :=
    (LinearMap.liftBaseChangeEquiv K).surjective.subsingleton
  have outside : p ∉ Module.support R (Q ⧸ U) := by
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct,
      not_nontrivial_iff_subsingleton]
    exact (Module.subsingleton_dual_iff K).mp hd
  rw [Module.support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus, Set.not_subset] at outside
  obtain ⟨h, kill, hp⟩ := outside
  refine ⟨x, h, hp, fun y => Submodule.mem_span_singleton.mp ?_⟩
  apply (Submodule.Quotient.mk_eq_zero U).mp
  rw [Submodule.Quotient.mk_smul]
  exact Module.mem_annihilator.mp kill _

private abbrev relations (x : Q) : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R Q x)

private theorem eval_image (x : Q) (f : Q →ₗ[R] B) :
    f x ∈ ((relations x).map (algebraMap R B)).annihilator := by
  apply Submodule.mem_annihilator.mpr
  intro b hb
  refine Submodule.span_induction ?_ (smul_zero _) ?_ ?_ hb
  · rintro _ ⟨r, hr, rfl⟩
    have rel : r • x = 0 := hr
    rw [smul_eq_mul, mul_comm, ← Algebra.smul_def, ← map_smul, rel, map_zero]
  · intro a b _ _ ha hb
    rw [smul_add, ha, hb, add_zero]
  · intro a b _ hb
    rw [smul_comm, hb, smul_zero]

private def evaluation (x : Q) :
    (Q →ₗ[R] B) →ₗ[B]
      ((relations x).map (algebraMap R B)).annihilator where
  toFun f := ⟨f x, eval_image B x f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- First define a functional on the cyclic submodule by quotient descent,
then extend it along multiplication by the denominator. -/
private theorem evaluation_bijective (x : Q) (h : R)
    (cover : ∀ y : Q, ∃ r : R, r • x = h • y) (unit : IsUnit (algebraMap R B h)) :
    Function.Bijective (evaluation (R := R) B x) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun f hf => LinearMap.ext fun y => ?_
    have zero : f x = 0 := congrArg Subtype.val hf
    obtain ⟨r, hr⟩ := cover y
    change f y = 0
    apply unit.mul_right_eq_zero.mp
    rw [← Algebra.smul_def, ← map_smul, ← hr, map_smul, zero, smul_zero]
  · rintro ⟨b, hb⟩
    let i := LinearMap.toSpanSingleton R Q x
    let j := LinearMap.toSpanSingleton R B b
    have rel : LinearMap.ker i ≤ LinearMap.ker j := by
      intro r hr
      change r • b = 0
      rw [Algebra.smul_def, mul_comm]
      exact Submodule.mem_annihilator.mp hb _ (Ideal.mem_map_of_mem _ hr)
    let l := ((LinearMap.ker i).liftQ j rel).comp i.quotKerEquivRange.symm.toLinearMap
    let t := (h • (LinearMap.id : Q →ₗ[R] Q)).codRestrict (LinearMap.range i) cover
    obtain ⟨u, inv⟩ := unit.exists_left_inv
    refine ⟨u • l.comp t, Subtype.ext ?_⟩
    have tx : t x = ⟨i h, LinearMap.mem_range_self i h⟩ := rfl
    change u * l (t x) = b
    rw [tx]
    change u * ((LinearMap.ker i).liftQ j rel)
      (i.quotKerEquivRange.symm ⟨i h, LinearMap.mem_range_self i h⟩) = b
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    change u * (h • b) = b
    rw [Algebra.smul_def, ← mul_assoc, inv, one_mul]

end Generator

theorem exists_nonempty_H0_linearEquiv_annihilator_of_fibreH0_le_one
    {R : Type u} [CommRing R] (G : CoherentBaseChange.TwoTermComplex.{u, u} R)
    (𝔭 : PrimeSpectrum R) (h𝔭 : G.fibreH0 𝔭 ≤ 1) :
    ∃ (h : R) (J : Ideal R), h ∉ 𝔭.asIdeal ∧
      ∀ (B : Type u) [CommRing B] [Algebra R B], IsUnit (algebraMap R B h) →
        Nonempty (G.H0 B ≃ₗ[B] (J.map (algebraMap R B)).annihilator) := by
  have dim : finrank 𝔭.asIdeal.ResidueField
      (G.representingModule →ₗ[R] 𝔭.asIdeal.ResidueField) ≤ 1 :=
    (cyclesEquiv 𝔭.asIdeal.ResidueField G).finrank_eq.symm.trans_le h𝔭
  obtain ⟨x, h, hp, cover⟩ := cyclicAt 𝔭 dim
  refine ⟨h, LinearMap.ker (LinearMap.toSpanSingleton R G.representingModule x), hp, ?_⟩
  intro B _ _ unit
  exact ⟨(cyclesEquiv B G).trans (LinearEquiv.ofBijective (evaluation (R := R) B x)
    (evaluation_bijective B x h cover unit))⟩

end CoherentBaseChange.TwoTermComplex
