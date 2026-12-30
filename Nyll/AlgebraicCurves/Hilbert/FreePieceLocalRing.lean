/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.SplitIfs
public import Nyll.AlgebraicCurves.Hilbert.Functor.Basic
public import Nyll.AlgebraicCurves.Hilbert.LinearEquivBaseChangePieceMap
public import Nyll.SchemeTheory.RingTheory.LinearAlgebra.ModuleFreeQuotientRange
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Nyll.SchemeTheory.RingTheory.Polynomial.MvPolynomialHomogeneous
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Lifting relations on a local base

Identify reduction with tensoring via the polynomial tensor equivalence.
The kernel comparison for projective cokernels lifts relations in degrees
zero and one. Their span lifts without a grading constraint. A final
homogeneous projection restores the required coefficient degree.
-/

public section

namespace AlgebraicGeometry.HilbertFunctor

open MvPolynomial
open scoped TensorProduct
open AlgebraicCurves.Hilbert.Proofs
open S_AlgebraicGeometry_HilbertFunctor_exists_linearEquiv_baseChange_piece_map.HilbPieceBC
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem ker_lifts {A M N : Type} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (f : M →ₗ[A] N)
    [Module.Projective A (N ⧸ LinearMap.range f)] (B : Type) [CommRing B] [Algebra A B] :
    LinearMap.ker (f.baseChange B) ≤ LinearMap.range ((LinearMap.ker f).subtype.baseChange B) := by
  let I := LinearMap.range f
  have splitting := (LinearMap.exact_subtype_mkQ I).split_tfae I.subtype_injective I.mkQ_surjective
  obtain ⟨r, hr⟩ := (splitting.out 1 2).mp
    (Module.projective_lifting_property I.mkQ LinearMap.id I.mkQ_surjective)
  have seq : Function.Exact (LinearMap.ker f).subtype f.rangeRestrict :=
    LinearMap.exact_iff.mpr (by rw [LinearMap.ker_rangeRestrict, Submodule.range_subtype])
  intro z hz
  apply (lTensor_exact B seq f.surjective_rangeRestrict z).mp
  have eq : r ∘ₗ f = f.rangeRestrict := by
    calc
      _ = r ∘ₗ I.subtype ∘ₗ f.rangeRestrict := by rw [LinearMap.subtype_comp_rangeRestrict]
      _ = _ := by rw [← LinearMap.comp_assoc, hr, LinearMap.id_comp]
  change f.lTensor B z = 0 at hz
  rw [← eq, LinearMap.lTensor_comp, LinearMap.comp_apply, hz, map_zero]

section

variable {A : Type} [CommRing A] {n m g : ℕ}

local notation "P" => MvPolynomial (Fin (n + 1)) A
local notation "V" => homogeneousSubmodule (Fin (n + 1)) A

private theorem formsFree (d : ℕ) : Module.Free A ↥(V d) := by
  rw [homogeneousSubmodule_eq_finsupp_supported]
  exact Module.Free.of_basis (basisRestrictSupport A {s : Fin (n + 1) →₀ ℕ | s.degree = d})

private noncomputable def part (d : ℕ) : P →ₗ[A] ↥(V d) :=
  (homogeneousComponent d).codRestrict _ (homogeneousComponent_mem d)

private theorem part_val {d : ℕ} (x : ↥(V d)) : part d x.val = x := by
  apply Subtype.ext
  change homogeneousComponent d x.val = x.val
  rw [homogeneousComponent_of_mem x.property, ite_eq_left rfl]

variable (F : Fin g → MvPolynomial (Fin (n + 1)) A) (hF : ∀ i, (F i).IsHomogeneous m)

private noncomputable def matrix (F : Fin g → P) (m d : ℕ) : (Fin g → ↥(V d)) →ₗ[A] ↥(V (m + d)) :=
  part (m + d) ∘ₗ ∑ i, LinearMap.mulRight A (F i) ∘ₗ (V d).subtype ∘ₗ
    LinearMap.proj (R := A) (φ := fun _ : Fin g => ↥(V d)) i

include hF in
private theorem matrix_apply (d : ℕ) (a : Fin g → ↥(V d)) :
    (matrix F m d a).val = ∑ i, (a i).val * F i := by
  simp only [matrix, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.mulRight_apply,
    Submodule.coe_subtype, LinearMap.proj_apply]
  change homogeneousComponent (m + d) (∑ i, (a i).val * F i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [homogeneousComponent_mul_of_isHomogeneous_right (hF i),
    homogeneousComponent_of_mem (a i).property, ite_eq_left rfl]

include hF in
private theorem projected (d : ℕ) (b : Fin g → P) :
    matrix F m d (fun i => part d (b i)) = part (m + d) (∑ i, b i * F i) := by
  apply Subtype.ext
  rw [matrix_apply F hF]
  change _ = homogeneousComponent (m + d) (∑ i, b i * F i)
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (homogeneousComponent_mul_of_isHomogeneous_right (hF i) _ _).symm

include hF in
private theorem image_eq (d : ℕ) :
    LinearMap.range (matrix F m d) = relations (Ideal.span (Set.range F)) (m + d) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨a, rfl⟩
    change (matrix F m d a).val ∈ Ideal.span (Set.range F)
    rw [matrix_apply F hF]
    exact Ideal.mem_span_range_iff_exists_fun.mpr ⟨fun i => (a i).val, rfl⟩
  · intro x hx
    obtain ⟨b, eq⟩ := Ideal.mem_span_range_iff_exists_fun.mp
      (show x.val ∈ Ideal.span (Set.range F) from hx)
    exact ⟨_, (projected F hF d b).trans ((congrArg (part (m + d)) eq).trans (part_val x))⟩

include hF in
private theorem below {e : ℕ} (lt : e < m) :
    Module.Free A (piece (Ideal.span (Set.range F)) e) := by
  have := formsFree (n := n) (A := A) e
  have zero : relations (Ideal.span (Set.range F)) e = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
    obtain ⟨b, eq⟩ := Ideal.mem_span_range_iff_exists_fun.mp
      (show x.val ∈ Ideal.span (Set.range F) from hx)
    rw [← part_val x, ← eq, map_sum]
    refine Finset.sum_eq_zero fun i _ => Subtype.ext ?_
    change homogeneousComponent e (b i * F i) = 0
    erw [← decomposition.decompose'_apply,
      DirectSum.coe_decompose_mul_of_right_mem (𝒜 := V) (a := b i) e
        (show F i ∈ V m from hF i), ite_eq_right lt.not_ge]
  exact Module.Free.of_equiv (Submodule.quotEquivOfEqBot _ zero).symm

variable [IsLocalRing A]

local notation "K" => IsLocalRing.ResidueField A
local notation "ρ" =>
  (MvPolynomial.map (IsLocalRing.residue A) : P →+* MvPolynomial (Fin (n + 1)) K)

private theorem tensor_eq {d : ℕ} (x y : ↥(V d)) :
    (1 : K) ⊗ₜ[A] x = 1 ⊗ₜ[A] y ↔ ρ x.val = ρ y.val := by
  let E := algebraTensorAlgEquiv (σ := Fin (n + 1)) A K
  have eq (z : ↥(V d)) : E ((1 : K) ⊗ₜ[A] z.val) = ρ z.val := by
    rw [algebraTensorAlgEquiv_tmul, one_smul]
    rfl
  rw [← eq, ← eq, E.injective.eq_iff]
  constructor
  · intro h
    exact congrArg ((V d).subtype.baseChange K) h
  · intro h
    have result := congrArg ((part d).baseChange K) h
    rwa [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, part_val, part_val] at result

private theorem tensor_family {d : ℕ} (x y : Fin g → ↥(V d)) :
    (1 : K) ⊗ₜ[A] x = 1 ⊗ₜ[A] y ↔ ∀ i, ρ (x i).val = ρ (y i).val := by
  let e := TensorProduct.piRight A K K (fun _ : Fin g => ↥(V d))
  rw [← e.injective.eq_iff, funext_iff]
  refine forall_congr' fun i => ?_
  exact tensor_eq (x i) (y i)

private theorem tensor_zero {d : ℕ} (x : ↥(V d)) :
    (1 : K) ⊗ₜ[A] x = 0 ↔ ρ x.val = 0 := by
  simpa only [TensorProduct.tmul_zero, Submodule.coe_zero, map_zero] using tensor_eq x 0

private def Liftable (F : Fin g → P)
    (c : Fin g → MvPolynomial (Fin (n + 1)) K) : Prop :=
  ∃ b : Fin g → P, (∀ i, ρ (b i) = c i) ∧ ∑ i, b i * F i = 0

include hF in
private theorem liftSmall (d : ℕ)
    (projective : Module.Projective A (piece (Ideal.span (Set.range F)) (m + d)))
    (c : Fin g → MvPolynomial (Fin (n + 1)) K) (degree : ∀ i, (c i).IsHomogeneous d)
    (rel : ∑ i, c i * ρ (F i) = 0) : Liftable F c := by
  classical
  have := formsFree (A := A) (n := n) d
  have := formsFree (A := A) (n := n) (m + d)
  let f := matrix F m d
  have : Module.Projective A (↥(V (m + d)) ⧸ LinearMap.range f) :=
    Module.Projective.of_equiv (Submodule.quotEquivOfEq _ _ (image_eq F hF d)).symm
  have onto := ker_lifts f K
  choose b hb using fun i =>
    MvPolynomial.map_surjective (IsLocalRing.residue A) IsLocalRing.residue_surjective (c i)
  let a := fun i => part d (b i)
  have coeff (i) : ρ (a i).val = c i := by
    change ρ (homogeneousComponent d (b i)) = _
    rw [← homogeneousComponent_map, hb i, homogeneousComponent_of_mem
      ((mem_homogeneousSubmodule d _).mpr (degree i)), ite_eq_left rfl]
  have cycle : (1 : K) ⊗ₜ[A] a ∈ LinearMap.ker (f.baseChange K) := by
    rw [LinearMap.mem_ker, LinearMap.baseChange_tmul, tensor_zero]
    unfold f
    rw [matrix_apply F hF]
    simp only [map_sum, map_mul, coeff, rel]
  obtain ⟨t, ht⟩ := onto cycle
  obtain ⟨z, rfl⟩ := TensorProduct.mk_surjective A (LinearMap.ker f) K
    IsLocalRing.residue_surjective t
  have same : (1 : K) ⊗ₜ[A] z.val = 1 ⊗ₜ[A] a := by
    erw [LinearMap.baseChange_tmul] at ht
    exact ht
  refine ⟨fun i => (z.val i).val, fun i => ((tensor_family _ _).mp same i).trans (coeff i), ?_⟩
  rw [← matrix_apply F hF d z.val]
  exact congrArg Subtype.val (show f z.val = 0 from z.property)

include hF in
private theorem freeAbove (d : ℕ)
    (lift : ∀ c : Fin g → MvPolynomial (Fin (n + 1)) K,
      (∀ i, (c i).IsHomogeneous d) → ∑ i, c i * ρ (F i) = 0 → Liftable F c) :
    Module.Free A (piece (Ideal.span (Set.range F)) (m + d)) := by
  have := formsFree (A := A) (n := n) (m + d)
  change Module.Free A (↥(V (m + d)) ⧸ relations (Ideal.span (Set.range F)) (m + d))
  rw [← image_eq F hF d]
  apply Module.free_quotient_range_of_ker_baseChange_residueField_le
  intro t ht
  obtain ⟨a, rfl⟩ := TensorProduct.mk_surjective A (Fin g → ↥(V d)) K
    IsLocalRing.residue_surjective t
  erw [LinearMap.mem_ker, LinearMap.baseChange_tmul, tensor_zero, matrix_apply F hF] at ht
  have deg (i) := (show (a i).val.IsHomogeneous d from (a i).property).map (IsLocalRing.residue A)
  obtain ⟨b, hb, rel⟩ := lift _ deg (by simpa only [map_sum, map_mul] using ht)
  have zero : (fun i => part d (b i)) ∈ LinearMap.ker (matrix F m d) := by
    rw [LinearMap.mem_ker, projected F hF, rel, map_zero]
  refine ⟨(1 : K) ⊗ₜ[A] (⟨_, zero⟩ : LinearMap.ker (matrix F m d)), ?_⟩
  rw [LinearMap.baseChange_tmul]
  apply (tensor_family _ _).mpr
  intro i
  change ρ (homogeneousComponent d (b i)) = ρ (a i).val
  rw [← homogeneousComponent_map, hb, homogeneousComponent_of_mem
    ((mem_homogeneousSubmodule d _).mpr (deg i)), ite_eq_left rfl]

end

theorem free_piece_of_isLocalRing_of_forall_relation_mem_span
    (n m g : ℕ) (A : Type) [CommRing A] [IsLocalRing A]
    (F : Fin g → MvPolynomial (Fin (n + 1)) A) (hF : ∀ i, (F i).IsHomogeneous m)
    (h₀ : Module.Projective A (piece (Ideal.span (Set.range F)) m))
    (h₁ : Module.Projective A (piece (Ideal.span (Set.range F)) (m + 1)))
    (hrel : ∀ (d : ℕ) (c : Fin g → MvPolynomial (Fin (n + 1)) (IsLocalRing.ResidueField A)),
      (∀ i, (c i).IsHomogeneous d) →
      ∑ i, c i * MvPolynomial.map (IsLocalRing.residue A) (F i) = 0 →
      c ∈ Submodule.span (MvPolynomial (Fin (n + 1)) (IsLocalRing.ResidueField A))
        {l : Fin g → MvPolynomial (Fin (n + 1)) (IsLocalRing.ResidueField A) |
          (∃ d' ≤ 1, ∀ i, (l i).IsHomogeneous d') ∧
          ∑ i, l i * MvPolynomial.map (IsLocalRing.residue A) (F i) = 0}) :
    ∀ e, Module.Free A (piece (Ideal.span (Set.range F)) e) := by
  classical
  intro e
  rcases lt_or_ge e m with lt | ge
  · exact below F hF lt
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ge
  refine freeAbove F hF d ?_
  intro c degree rel
  have mem := hrel d c degree rel
  clear degree rel
  induction mem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨j, hj, homogeneous⟩, relation⟩ := hx
    refine liftSmall F hF j ?_ x homogeneous relation
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · exact h₀
    · exact h₁
  | zero => exact ⟨0, fun i => map_zero _, by
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, ea⟩ := hx
    obtain ⟨b, hb, eb⟩ := hy
    refine ⟨a + b, fun i => ?_, ?_⟩
    · rw [Pi.add_apply, map_add, ha, hb, Pi.add_apply]
    · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ea, eb, add_zero]
  | smul r x _ hx =>
    obtain ⟨a, ha, eq⟩ := hx
    obtain ⟨s, rfl⟩ := MvPolynomial.map_surjective (IsLocalRing.residue A)
      IsLocalRing.residue_surjective r
    refine ⟨fun i => s * a i, fun i => ?_, ?_⟩
    · rw [map_mul, ha, Pi.smul_apply, smul_eq_mul]
    · simp only [mul_assoc, ← Finset.mul_sum, eq, mul_zero]

end AlgebraicGeometry.HilbertFunctor
