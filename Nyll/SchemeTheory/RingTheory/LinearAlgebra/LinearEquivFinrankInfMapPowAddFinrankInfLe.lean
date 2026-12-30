/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Tactic.Choose
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Comparing opposite translates of invariant subspaces

In the ambient quotient, each cyclic orbit is the image of polynomials
of bounded degree by division by a monic annihilator. On the resulting
finite-dimensional quotients, rank-nullity and eventual kernel-range
disjointness compare the two projections of an intersection.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Foundations.Algebra.Proofs
namespace LinearEquiv_exists_forall_finrank_inf_map_pow_add_finrank_inf_le

noncomputable section
open Submodule LinearMap Module

namespace Ef8d
variable {k : Type*} [Field k] {W : Type*} [AddCommGroup W] [Module k W]

theorem map_pow_le {ψ : W →ₗ[k] W} {S : Submodule k W} (hS : S.map ψ ≤ S) :
    ∀ M : ℕ, S.map (ψ^M) ≤ S := by
  intro M y hy
  obtain ⟨x, hx, rfl⟩ := hy
  induction M with
  | zero => exact hx
  | succ i ih =>
    rw [pow_succ']
    exact hS ⟨_, ih, rfl⟩

theorem mem_of_pow_map {ψ : W →ₗ[k] W} {S : Submodule k W} (hS : S.map ψ ≤ S)
    (M : ℕ) {x : W} (hx : x ∈ S) : (ψ^M) x ∈ S :=
  map_pow_le hS M ⟨x, hx, rfl⟩

/-- Restrict to the invariant submodule before passing to the quotient. -/
def barEnd (φ : W →ₗ[k] W) (P B : Submodule k W)
    (hP : P.map φ ≤ P) (hB : B.map φ ≤ B) :
    (B ⧸ P.comap B.subtype) →ₗ[k] (B ⧸ P.comap B.subtype) :=
  let r := φ.restrict (p := B) (q := B) (fun x hx => hB ⟨x, hx, rfl⟩)
  (P.comap B.subtype).mapQ _ r fun x hx => hP ⟨x.val, hx, rfl⟩

private theorem stable_eval {φ : W →ₗ[k] W} {P : Submodule k W}
    (hP : P.map φ ≤ P) {x : W} (hx : x ∈ P) (q : Polynomial k) :
    Polynomial.aeval φ q x ∈ P := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply]
    exact P.add_mem hp hq
  | monomial i a =>
    rw [Polynomial.aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply]
    exact P.smul_mem _ (mem_of_pow_map hP i hx)

theorem finiteDimensional_quot_of_monicTorsion
    (φ : W →ₗ[k] W) (P B : Submodule k W)
    (hP : P.map φ ≤ P) (_hB : B.map φ ≤ B)
    (S : Submodule k W) (hSB : S ≤ B) [FiniteDimensional k S]
    (hgen : B ≤ ⨆ j : ℕ, S.map (φ ^ j))
    (htor : ∀ y ∈ B, ∃ c : Polynomial k, c.Monic ∧ Polynomial.aeval φ c y ∈ P) :
    FiniteDimensional k (B ⧸ P.comap B.subtype) := by
  classical
  obtain ⟨G, spanG⟩ := Module.Finite.iff_fg.mp (inferInstance : Module.Finite k S)
  have inside (i : G) : i.val ∈ B := hSB (spanG ▸ Submodule.subset_span i.property)
  choose c monic killed using fun i : G => htor i.val (inside i)
  let orbit (i : G) : Polynomial k →ₗ[k] (W ⧸ P) :=
    { toFun := fun q => P.mkQ (Polynomial.aeval φ q i.val)
      map_add' := fun p q => by rw [map_add, LinearMap.add_apply, map_add]
      map_smul' := fun r q => by
        rw [RingHom.id_apply, map_smul, LinearMap.smul_apply, map_smul] }
  let piece (i : G) := (Polynomial.degreeLT k (c i).natDegree).map (orbit i)
  have fin (i : G) : FiniteDimensional k (piece i) := by
    have : FiniteDimensional k (Polynomial.degreeLT k (c i).natDegree) :=
      (Polynomial.degreeLTEquiv k (c i).natDegree).symm.finiteDimensional
    exact Module.Finite.map _ _
  have finite : FiniteDimensional k (⨆ i : G, piece i : Submodule k (W ⧸ P)) :=
    Submodule.finiteDimensional_iSup piece
  have contains (i : G) (q : Polynomial k) : orbit i q ∈ piece i := by
    let r := Polynomial.modByMonic q (c i)
    let b := Polynomial.divByMonic q (c i)
    have small : r ∈ Polynomial.degreeLT k (c i).natDegree := by
      apply Polynomial.mem_degreeLT.mpr
      exact (Polynomial.degree_modByMonic_lt q (monic i)).trans_eq
        (Polynomial.degree_eq_natDegree (monic i).ne_zero)
    refine ⟨r, small, ?_⟩
    have zero : orbit i (b * c i) = 0 := by
      change P.mkQ (Polynomial.aeval φ (b * c i) i.val) = _
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, map_mul, mul_apply_eq_comp]
      exact stable_eval hP (killed i) b
    have decomp : r + b * c i = q := by
      rw [mul_comm]
      exact Polynomial.modByMonic_add_div q (c i)
    have value := congrArg (orbit i) decomp
    rw [map_add, zero, add_zero] at value
    exact value
  let T := P.mkQ.comp B.subtype
  have bound : LinearMap.range T ≤ ⨆ i : G, piece i := by
    rw [show T = P.mkQ.comp B.subtype from rfl, LinearMap.range_comp, Submodule.range_subtype]
    refine (Submodule.map_mono hgen).trans ?_
    rw [Submodule.map_iSup]
    apply iSup_le
    intro j
    rw [← spanG, Submodule.map_span, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine (le_iSup piece (⟨x, hx⟩ : G)) ?_
    have mem := contains ⟨x, hx⟩ (Polynomial.X ^ j)
    change P.mkQ (Polynomial.aeval φ (Polynomial.X ^ j) x) ∈ piece ⟨x, hx⟩ at mem
    rw [map_pow, Polynomial.aeval_X] at mem
    exact mem
  have : FiniteDimensional k (LinearMap.range T) :=
    Module.Finite.of_injective (Submodule.inclusion bound) (Submodule.inclusion_injective bound)
  have kernel : LinearMap.ker T = P.comap B.subtype := by
    unfold T
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  rw [← kernel]
  exact T.quotKerEquivRange.symm.finiteDimensional

theorem fitting_step
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module k V₁] [FiniteDimensional k V₁]
    [AddCommGroup V₂] [Module k V₂] [FiniteDimensional k V₂]
    (f : V₁ →ₗ[k] V₁) (g : V₂ →ₗ[k] V₂) (S : Submodule k (V₁ × V₂)) :
    ∃ M₀, ∀ M ≥ M₀,
      Module.finrank k S ≤
        Module.finrank k ↥(S.map (LinearMap.prodMap (f ^ M) LinearMap.id) ⊔
          S.map (LinearMap.prodMap LinearMap.id (g ^ M))) := by
  obtain ⟨N, separated⟩ :=
    Filter.eventually_atTop.mp (Module.End.eventually_disjoint_ker_pow_range_pow f)
  refine ⟨N, fun M hM => ?_⟩
  let u := LinearMap.prodMap (f ^ M) (LinearMap.id : V₂ →ₗ[k] V₂)
  let v := LinearMap.prodMap (LinearMap.id : V₁ →ₗ[k] V₁) (g ^ M)
  let t := u.comp S.subtype
  let J := (LinearMap.ker t).map S.subtype
  have fixed (x : S) (hx : x ∈ LinearMap.ker t) :
      (f ^ M) x.val.1 = 0 ∧ x.val.2 = 0 := by
    have kill : t x = 0 := hx
    exact ⟨congrArg Prod.fst kill, congrArg Prod.snd kill⟩
  have subset : J ≤ S.map v := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x.val, x.property, Prod.ext rfl ?_⟩
    change (g ^ M) x.val.2 = x.val.2
    rw [(fixed x hx).2, map_zero]
  have disjoint : Disjoint (LinearMap.range t) J := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨y, hy⟩ ⟨x, hx, rfl⟩
    have fst : (f ^ M) y.val.1 = x.val.1 := congrArg Prod.fst hy
    exact Prod.ext (Submodule.disjoint_def.mp (separated M hM) _ (fixed x hx).1
      ⟨y.val.1, fst⟩) (fixed x hx).2
  have rank := LinearMap.finrank_range_add_finrank_ker t
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range t) J
  rw [disjoint.eq_bot, finrank_bot, add_zero,
    ← (Submodule.equivMapOfInjective S.subtype S.injective_subtype (LinearMap.ker t)).finrank_eq,
    rank] at dim
  rw [← dim]
  apply Submodule.finrank_mono
  exact sup_le_sup (by unfold t; rw [LinearMap.range_comp, Submodule.range_subtype])
    subset

variable (φ : W ≃ₗ[k] W) (P B P' B' : Submodule k W)

theorem pow_symm_pow (M : ℕ) (x : W) :
    ((φ.symm : W →ₗ[k] W) ^ M) (((φ : W →ₗ[k] W) ^ M) x) = x := by
  let e : (W ≃ₗ[k] W) →* (W →ₗ[k] W) := LinearEquiv.automorphismGroup.toLinearMapMonoidHom
  change (e φ⁻¹ ^ M) ((e φ ^ M) x) = x
  rw [← map_pow e φ⁻¹ M, ← map_pow e φ M, inv_pow]
  exact (φ ^ M).symm_apply_apply x

theorem pow_pow_symm (M : ℕ) (x : W) :
    ((φ : W →ₗ[k] W) ^ M) (((φ.symm : W →ₗ[k] W) ^ M) x) = x := by
  exact pow_symm_pow φ.symm M x

theorem barEnd_mkQ (ψ : W →ₗ[k] W) (P B : Submodule k W)
    (hP : P.map ψ ≤ P) (hB : B.map ψ ≤ B) (x : W) (hx : x ∈ B) :
    barEnd ψ P B hP hB ((P.comap B.subtype).mkQ ⟨x, hx⟩) =
      (P.comap B.subtype).mkQ ⟨ψ x, hB ⟨x, hx, rfl⟩⟩ := by
  rfl

theorem barEnd_pow_mkQ (ψ : W →ₗ[k] W) (P B : Submodule k W)
    (hP : P.map ψ ≤ P) (hB : B.map ψ ≤ B) (M : ℕ) (x : W) (hx : x ∈ B) :
    ((barEnd ψ P B hP hB) ^ M) ((P.comap B.subtype).mkQ ⟨x, hx⟩) =
      (P.comap B.subtype).mkQ ⟨(ψ^M) x, mem_of_pow_map hB M hx⟩ := by
  induction M generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ]
    refine (ih (ψ x) (hB ⟨x, hx, rfl⟩)).trans ?_
    apply congrArg (P.comap B.subtype).mkQ
    apply Subtype.ext
    change (ψ ^ j) (ψ x) = (ψ ^ (j + 1)) x
    rw [pow_succ]
    rfl

theorem symm_pow_mem_of_mem_map (M : ℕ) (x : W) (hx : x ∈ B'.map ((φ : W →ₗ[k] W) ^ M)) :
    ((φ.symm : W →ₗ[k] W) ^ M) x ∈ B' := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact (pow_symm_pow φ M y).symm ▸ hy

/-- Record both quotient classes in their original coordinates. -/
def Psi (M : ℕ) :
    ↥(B ⊓ B'.map ((φ : W →ₗ[k] W) ^ M)) →ₗ[k]
      (B ⧸ P.comap B.subtype) × (B' ⧸ P'.comap B'.subtype) :=
  let D := B ⊓ B'.map ((φ : W →ₗ[k] W) ^ M)
  let back : D →ₗ[k] B' :=
    (((φ.symm : W →ₗ[k] W) ^ M).comp D.subtype).codRestrict B'
      (fun x => symm_pow_mem_of_mem_map φ B' M x.val x.property.2)
  ((P.comap B.subtype).mkQ.comp (Submodule.inclusion inf_le_left)).prod
    ((P'.comap B'.subtype).mkQ.comp back)

theorem Psi_fst (M : ℕ) (z : ↥(B ⊓ B'.map ((φ : W →ₗ[k] W) ^ M))) :
    (Psi φ P B P' B' M z).1 = (P.comap B.subtype).mkQ ⟨z.val, z.property.1⟩ := rfl

theorem Psi_snd (M : ℕ) (z : ↥(B ⊓ B'.map ((φ : W →ₗ[k] W) ^ M))) :
    (Psi φ P B P' B' M z).2 =
      (P'.comap B'.subtype).mkQ ⟨((φ.symm:W→ₗ[k]W)^M) z.val,
        symm_pow_mem_of_mem_map φ B' M z.val z.property.2⟩ := rfl

theorem ker_Psi_eq (_hPB : P ≤ B) (_hP'B' : P' ≤ B') (M : ℕ) :
    LinearMap.ker (Psi φ P B P' B' M) =
      (P ⊓ P'.map ((φ : W →ₗ[k] W) ^ M)).comap
        (B ⊓ B'.map ((φ : W →ₗ[k] W) ^ M)).subtype := by
  refine Submodule.ext fun z => ?_
  rw [LinearMap.mem_ker, Prod.ext_iff, Psi_fst, Psi_snd,
    Prod.fst_zero, Prod.snd_zero, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
  change (z.val ∈ P ∧ ((φ.symm : W →ₗ[k] W) ^ M) z.val ∈ P') ↔
    z.val ∈ P ∧ z.val ∈ P'.map ((φ : W →ₗ[k] W) ^ M)
  exact and_congr_right fun _ =>
    ⟨fun hz => ⟨_, hz, pow_pow_symm φ M z.val⟩, symm_pow_mem_of_mem_map φ P' M z.val⟩

theorem range_Psi_superset
    (hP : P.map (φ : W →ₗ[k] W) ≤ P) (hB : B.map (φ : W →ₗ[k] W) ≤ B)
    (hP' : P'.map (φ.symm : W →ₗ[k] W) ≤ P') (hB' : B'.map (φ.symm : W →ₗ[k] W) ≤ B')
    (M : ℕ) :
    (LinearMap.range (Psi φ P B P' B' 0)).map
        (LinearMap.prodMap ((barEnd (φ : W →ₗ[k] W) P B hP hB) ^ M) LinearMap.id) ⊔
      (LinearMap.range (Psi φ P B P' B' 0)).map
        (LinearMap.prodMap LinearMap.id ((barEnd (φ.symm : W →ₗ[k] W) P' B' hP' hB') ^ M))
      ≤ LinearMap.range (Psi φ P B P' B' M) := by
  have lift (x y : W) (hx : x ∈ B) (hy : y ∈ B')
      (eq : ((φ : W →ₗ[k] W) ^ M) y = x) :
      ((P.comap B.subtype).mkQ ⟨x, hx⟩, (P'.comap B'.subtype).mkQ ⟨y, hy⟩) ∈
        LinearMap.range (Psi φ P B P' B' M) := by
    refine ⟨⟨x, hx, y, hy, eq⟩, Prod.ext rfl ?_⟩
    rw [Psi_snd]
    apply congrArg (P'.comap B'.subtype).mkQ
    apply Subtype.ext
    change ((φ.symm : W →ₗ[k] W) ^ M) x = y
    rw [← eq, pow_symm_pow]
  apply sup_le
  · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    have hz := symm_pow_mem_of_mem_map φ B' 0 z.val z.property.2
    rw [LinearMap.prodMap_apply, Psi_fst, Psi_snd, barEnd_pow_mkQ]
    exact lift _ z.val (mem_of_pow_map hB M z.property.1) hz rfl
  · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    have hz : z.val ∈ B' := symm_pow_mem_of_mem_map φ B' 0 z.val z.property.2
    rw [LinearMap.prodMap_apply, Psi_fst, Psi_snd, barEnd_pow_mkQ]
    exact lift z.val _ z.property.1 (mem_of_pow_map hB' M hz) (pow_pow_symm φ M _)

private theorem intersection_rank (hPB : P ≤ B) (hP'B' : P' ≤ B') (M : ℕ)
    [FiniteDimensional k ↥(B ⊓ B'.map ((φ : W →ₗ[k] W) ^ M))] :
    Module.finrank k ↥(LinearMap.range (Psi φ P B P' B' M)) +
      Module.finrank k ↥(P ⊓ P'.map ((φ : W →ₗ[k] W) ^ M)) =
      Module.finrank k ↥(B ⊓ B'.map ((φ : W →ₗ[k] W) ^ M)) := by
  have le : P ⊓ P'.map ((φ : W →ₗ[k] W) ^ M) ≤ B ⊓ B'.map ((φ : W →ₗ[k] W) ^ M) :=
    inf_le_inf hPB (Submodule.map_mono hP'B')
  have rank := LinearMap.finrank_range_add_finrank_ker (Psi φ P B P' B' M)
  rw [ker_Psi_eq _ _ _ _ _ hPB hP'B', (Submodule.comapSubtypeEquivOfLe le).finrank_eq] at rank
  exact rank

end Ef8d

open Ef8d in
theorem _root_.LinearEquiv.exists_forall_finrank_inf_map_pow_add_finrank_inf_le
    {k : Type*} [Field k] {W : Type*} [AddCommGroup W] [Module k W]
    (φ : W ≃ₗ[k] W) (P B P' B' : Submodule k W) (hPB : P ≤ B) (hP'B' : P' ≤ B')
    (hP : P.map (φ : W →ₗ[k] W) ≤ P) (hB : B.map (φ : W →ₗ[k] W) ≤ B)
    (hP' : P'.map (φ.symm : W →ₗ[k] W) ≤ P') (hB' : B'.map (φ.symm : W →ₗ[k] W) ≤ B')
    (hfin : ∀ M : ℕ, FiniteDimensional k ↥(B ⊓ B'.map ((φ : W →ₗ[k] W) ^ M)))
    (hgen : ∃ M₁ : ℕ, B ≤ ⨆ j : ℕ,
      (B ⊓ B'.map ((φ : W →ₗ[k] W) ^ M₁)).map ((φ : W →ₗ[k] W) ^ j))
    (hgen' : ∃ M₁ : ℕ, B' ≤ ⨆ j : ℕ,
      (B' ⊓ B.map ((φ.symm : W →ₗ[k] W) ^ M₁)).map ((φ.symm : W →ₗ[k] W) ^ j))
    (htor : ∀ y ∈ B, ∃ c : Polynomial k, c.Monic ∧
      Polynomial.aeval (φ : W →ₗ[k] W) c y ∈ P)
    (htor' : ∀ y ∈ B', ∃ c : Polynomial k, c.Monic ∧
      Polynomial.aeval (φ.symm : W →ₗ[k] W) c y ∈ P') :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      Module.finrank k ↥(P ⊓ P'.map ((φ : W →ₗ[k] W) ^ M)) + Module.finrank k ↥(B ⊓ B') ≤
        Module.finrank k ↥(B ⊓ B'.map ((φ : W →ₗ[k] W) ^ M)) +
          Module.finrank k ↥(P ⊓ P') := by
  classical
  obtain ⟨i, forward⟩ := hgen
  obtain ⟨j, backward⟩ := hgen'
  have dimForward := hfin i
  have : FiniteDimensional k (B ⧸ P.comap B.subtype) :=
    finiteDimensional_quot_of_monicTorsion _ _ _ hP hB
      (B ⊓ B'.map ((φ : W →ₗ[k] W) ^ i)) inf_le_left forward htor
  have back : FiniteDimensional k ↥(B' ⊓ B.map ((φ.symm : W →ₗ[k] W) ^ j)) := by
    let A := B ⊓ B'.map ((φ : W →ₗ[k] W) ^ j)
    let inv := (φ.symm : W →ₗ[k] W) ^ j
    have bound : B' ⊓ B.map inv ≤ A.map inv := by
      rintro _ ⟨hx, y, hy, rfl⟩
      exact ⟨y, ⟨hy, inv y, hx, pow_pow_symm φ j y⟩, rfl⟩
    have : FiniteDimensional k A := hfin j
    have : FiniteDimensional k (A.map inv) := Module.Finite.map _ _
    exact Module.Finite.of_injective (Submodule.inclusion bound)
      (Submodule.inclusion_injective bound)
  have : FiniteDimensional k (B' ⧸ P'.comap B'.subtype) :=
    finiteDimensional_quot_of_monicTorsion _ _ _ hP' hB'
      (B' ⊓ B.map ((φ.symm : W →ₗ[k] W) ^ j)) inf_le_left backward htor'
  obtain ⟨N, larger⟩ := fitting_step (barEnd _ _ _ hP hB) (barEnd _ _ _ hP' hB')
    (LinearMap.range (Psi φ P B P' B' 0))
  refine ⟨N, fun M hM => ?_⟩
  have grow := (larger M hM).trans
    (Submodule.finrank_mono (range_Psi_superset φ P B P' B' hP hB hP' hB' M))
  have currentDim := hfin M
  have initialDim := hfin 0
  have current := intersection_rank φ P B P' B' hPB hP'B' M
  have initial := intersection_rank φ P B P' B' hPB hP'B' 0
  have trivial (U : Submodule k W) : U.map ((φ : W →ₗ[k] W) ^ 0) = U :=
    by rw [pow_zero, show (1 : W →ₗ[k] W) = LinearMap.id from rfl, Submodule.map_id]
  have h₀ : Module.finrank k ↥(P ⊓ P'.map ((φ : W →ₗ[k] W) ^ 0)) =
      Module.finrank k ↥(P ⊓ P') := by rw [trivial]
  have h₁ : Module.finrank k ↥(B ⊓ B'.map ((φ : W →ₗ[k] W) ^ 0)) =
      Module.finrank k ↥(B ⊓ B') := by rw [trivial]
  omega

end
end LinearEquiv_exists_forall_finrank_inf_map_pow_add_finrank_inf_le
end AlgebraicCurves.Foundations.Algebra.Proofs
end ProofImplementation
