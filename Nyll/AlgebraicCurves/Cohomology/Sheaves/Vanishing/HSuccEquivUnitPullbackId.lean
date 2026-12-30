/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Tactic.Choose
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.SchemeTheory.Cohomology.Sheaves.DoubleComplex
public import Nyll.AlgebraicCurves.Cohomology.Cech.BiCech
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.BoundedCochainTensor
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.OrderedAffineCoverCochainPullback
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafLerayDoubleComplex
public import Nyll.SchemeTheory.HomologicalAlgebra.DoubleComplexHTotEquivMkEqMkSingle
public import Nyll.SchemeTheory.HomologicalAlgebra.DoubleComplexHTotTransposeEquivMkEqMkSwap
public import Nyll.SchemeTheory.HomologicalAlgebra.DoubleComplexHTotEquiv
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModulePresheafLerayHTotEquiv
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.DUnitPullback
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.LerayDTotEqSingleBiAugUnitPullbackSubSingleId
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.LerayLevelwiseEquivTransposeId

import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.LinearMapApplyEqUnitPullback

/-! # The two edge embeddings for a refinement of affine covers -/

public section

open CategoryTheory DoubleComplex

universe u

namespace AlgebraicGeometry.OModulePresheaf

/-- The sign on the edge of the total complex is always positive, in every degree. -/
private theorem exchangeEdges {R : Type u} [CommRing R] (D T : Bounded R)
    (e : ∀ p q, D.C p q ≃ₗ[R] (transpose T).C p q)
    (h : ∀ p q x, e (p + 1) q (D.dH p q x) = (transpose T).dH p q (e p q x))
    (v : ∀ p q x, e p (q + 1) (D.dV p q x) = (transpose T).dV p q (e p q x)) (n : ℕ) :
    ∃ f : HTot D n ≃ₗ[R] HTot T n, ∀ a : D.C 0 n,
      ∀ ha : (Pi.single ⟨(0, n), Nat.zero_add n⟩ a : Tot D n) ∈ LinearMap.ker (dTot D n),
      ∃ hb : (Pi.single ⟨(n, 0), rfl⟩ (e 0 n a) : Tot T n) ∈ LinearMap.ker (dTot T n),
        f (Submodule.Quotient.mk ⟨_, ha⟩) = Submodule.Quotient.mk ⟨_, hb⟩ := by
  obtain ⟨l, hl⟩ := exists_HTot_equiv_of_levelwise_equiv_pinned D (transpose T) e h v n
  obtain ⟨r, hr⟩ := exists_HTot_transpose_equiv_mk_eq_mk_swap T n
  refine ⟨l.trans r, fun a ha => ?_⟩
  obtain ⟨hu, left⟩ := hl ⟨_, ha⟩
  obtain ⟨hw, right⟩ := hr _ hu
  have eq : (fun i : Diag n => (-1 : ℤ) ^ (i.val.1 * i.val.2) •
      (show T.C i.val.1 i.val.2 from e i.val.2 i.val.1
        ((Pi.single ⟨(0, n), Nat.zero_add n⟩ a : Tot D n)
          ⟨(i.val.2, i.val.1), (Nat.add_comm _ _).trans i.property⟩))) =
        (Pi.single ⟨(n, 0), rfl⟩ (e 0 n a) : Tot T n) := by
    funext i
    obtain ⟨⟨m, k⟩, hm⟩ := i
    cases k with
    | zero =>
      change m = n at hm
      subst m
      simp only [Pi.single_eq_same, Nat.mul_zero, pow_zero]
      erw [Pi.single_eq_same]
      exact one_smul ℤ _
    | succ k =>
      have lne : (⟨(k+1, m), (Nat.add_comm _ _).trans hm⟩ : Diag n) ≠ ⟨(0, n), Nat.zero_add n⟩ :=
        fun h => Nat.succ_ne_zero k (congrArg (fun j : Diag n => j.val.1) h)
      have rne : (⟨(m, k+1), hm⟩ : Diag n) ≠ ⟨(n, 0), rfl⟩ :=
        fun h => Nat.succ_ne_zero k (congrArg (fun j : Diag n => j.val.2) h)
      erw [Pi.single_eq_of_ne lne, Pi.single_eq_of_ne rne, map_zero]
      exact smul_zero (A := T.C m (k+1)) ((-1 : ℤ) ^ (m * (k+1)))
  refine ⟨by rw [← eq]; exact hw, ?_⟩
  rw [LinearEquiv.trans_apply, left, right]
  exact congrArg Submodule.Quotient.mk (Subtype.ext eq)

open Leray

theorem exists_HSucc_equiv_unitPullback_id_of_isSeparated
    {R : Type u} [CommRing R] {X : Scheme.{u}} (π : X ⟶ Spec (CommRingCat.of R)) [IsSeparated π]
    (𝔓 𝒲 : X.OrderedAffineCover) (lam : 𝒲.ι → 𝔓.ι) (hlam : ∀ w, 𝒲.U w ≤ (𝟙 X) ⁻¹ᵁ 𝔓.U (lam w)) :
    ∃ (e₀ : ↥((OModulePresheaf.unit π).H0 𝔓) ≃ₗ[R] ↥((OModulePresheaf.unit π).H0 𝒲))
      (e : ∀ n : ℕ, (OModulePresheaf.unit π).HSucc 𝔓 n ≃ₗ[R] (OModulePresheaf.unit π).HSucc 𝒲 n),
      (∀ z : ↥((OModulePresheaf.unit π).H0 𝔓),
        ((e₀ z : ↥((OModulePresheaf.unit π).H0 𝒲)) : (OModulePresheaf.unit π).cochain 𝒲 0) =
          OModulePresheaf.unitPullback (πX := π) (𝟙 X) 𝒲 𝔓 lam hlam 0 z.val) ∧
      (∀ (n : ℕ) (z : ↥(LinearMap.ker ((OModulePresheaf.unit π).d 𝔓 (n + 1)))),
        ∃ hz : OModulePresheaf.unitPullback (πX := π) (𝟙 X) 𝒲 𝔓 lam hlam (n + 1) z.val ∈
            LinearMap.ker ((OModulePresheaf.unit π).d 𝒲 (n + 1)),
          e n (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨_, hz⟩) := by
  rw [← Category.id_comp π]
  let F := unit (𝟙 X ≫ π)
  let edge (A B : X.OrderedAffineCover) :=
    let rows := rows_exact (𝟙 X) π A B
    exists_HTot_equiv_mk_eq_mk_single_of_rows_exact_of_augmentation
      (LerayDblCpx (𝟙 X) π A B) (F.cochain B) (F.d B) (biAug (𝟙 X) π A B) rows.2.2
      (dV_comp_biAug (𝟙 X) π A B) rows.2.1 rows.1
  obtain ⟨⟨a, ha⟩, a'⟩ := edge 𝒲 𝔓
  obtain ⟨⟨b, hb⟩, b'⟩ := edge 𝔓 𝒲
  obtain ⟨e, hor, vert, val⟩ := exists_levelwise_equiv_transpose_id π 𝔓 𝒲
  let flip := exchangeEdges (LerayDblCpx (𝟙 X) π 𝒲 𝔓) (LerayDblCpx (𝟙 X) π 𝔓 𝒲)
    e hor vert
  let u := unitPullback (πX := 𝟙 X ≫ π) (πY := 𝟙 X ≫ π) (𝟙 X) 𝒲 𝔓 lam hlam
  have cycles (n : ℕ) (z : LinearMap.ker (F.d 𝔓 n)) : u n z.val ∈ LinearMap.ker (F.d 𝒲 n) := by
    obtain ⟨L, hL⟩ := exists_linearMap_apply_eq_unitPullback (𝟙 X ≫ π) (𝟙 X ≫ π) (𝟙 X)
      (Category.id_comp _) 𝒲 𝔓 lam hlam (n + 1)
    unfold u
    rw [LinearMap.mem_ker, d_unitPullback, LinearMap.mem_ker.mp z.property, ← hL, map_zero]
  have column (n : ℕ) (z : F.cochain 𝔓 n) :
      (e 0 n (biAug (𝟙 X) π 𝒲 𝔓 n z) : biC (𝟙 X) π 𝔓 𝒲 n 0) =
        fun i : BiIdx 𝔓 𝒲 n 0 => (X.presheaf.map (homOfLE ((inf_le_right :
          biOpen (𝟙 X) 𝔓 𝒲 n 0 i.1 i.2 ≤ (𝟙 X) ⁻¹ᵁ 𝔓.inter i.1).trans
            (Scheme.Hom.id_preimage _).le)).op).hom (z i.1) := by
    funext i
    obtain ⟨s, t⟩ := i
    erw [val, biAug_apply, ← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  obtain ⟨same, homotopy⟩ := exists_dTot_eq_single_biAug_unitPullback_sub_single_id π 𝔓 𝒲 lam hlam
  refine ⟨(a.trans (flip 0).choose).trans b.symm, fun n =>
    ((a' n).choose.trans (flip (n+1)).choose).trans (b' n).choose.symm, ?_, ?_⟩
  · intro z
    obtain ⟨hx, hx'⟩ := ha z.val z.property
    obtain ⟨hy, hy'⟩ := hb _ (cycles 0 z)
    obtain ⟨_, image⟩ := (flip 0).choose_spec _ hx
    suffices eq : b.symm ((flip 0).choose (a z)) = ⟨_, cycles 0 z⟩ by
      exact congrArg Subtype.val eq
    rw [LinearEquiv.symm_apply_eq, show z = ⟨z.val, z.property⟩ from rfl, hx', image, hy']
    exact congrArg Submodule.Quotient.mk (Subtype.ext
      (congrArg (Pi.single (M := fun i : Diag 0 =>
        (LerayDblCpx (𝟙 X) π 𝔓 𝒲).C i.val.1 i.val.2) ⟨(0, 0), rfl⟩)
        ((column 0 z.val).trans (same z).symm)))
  · intro n z
    obtain ⟨hx, hx'⟩ := (a' n).choose_spec z.val z.property
    obtain ⟨hy, hy'⟩ := (b' n).choose_spec _ (cycles (n+1) z)
    obtain ⟨_, image⟩ := (flip (n+1)).choose_spec _ hx
    obtain ⟨w, hw⟩ := homotopy n z
    refine ⟨cycles (n+1) z, ?_⟩
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq,
      show z = ⟨z.val, z.property⟩ from rfl, hx', image, hy']
    symm
    apply (Submodule.Quotient.eq _).mpr
    refine ⟨w, ?_⟩
    rw [hw, ← column]
    rfl

end AlgebraicGeometry.OModulePresheaf
