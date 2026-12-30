/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.Logic.Equiv.Sum

/-!
# Integral symplectic bases

Split off a hyperbolic plane by taking the kernel of its two coordinate functionals.
The inverse of the resulting direct sum decomposition extends forms on the kernel.
-/

@[expose] public section

open LinearMap (BilinForm)
open Module (Basis)

namespace AlgebraicCurves.Foundations.Algebra.Proofs.Matrix_exists_transpose_mul_mul_eq_J
namespace SymplecticNormalFormZ

theorem exists_basis (k : ℕ) :
    ∀ (M : Type*) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M],
      Module.finrank ℤ M = k → ∀ B : BilinForm ℤ M, (∀ x, B x x = 0) →
      (∀ x, (∀ y, B x y = 0) → x = 0) → (∀ φ : Module.Dual ℤ M, ∃ x, ∀ y, B x y = φ y) →
      ∃ (ι : Type) (_ : Fintype ι) (e : Module.Basis (ι ⊕ ι) ℤ M),
        (∀ i j, B (e (Sum.inl i)) (e (Sum.inl j)) = 0) ∧
        (∀ i j, B (e (Sum.inr i)) (e (Sum.inr j)) = 0) ∧
        (∀ i, B (e (Sum.inr i)) (e (Sum.inl i)) = 1) ∧
        (∀ i j, i ≠ j → B (e (Sum.inr i)) (e (Sum.inl j)) = 0) := by
  classical
  induction k using Nat.strong_induction_on with
  | _ k recBasis =>
  intro M _ _ _ dim B alt sep onto
  have : Module.IsTorsionFree ℤ M := Module.free_iff_isTorsionFree.mp inferInstance
  by_cases small : k = 0
  · have : Subsingleton M := Module.finrank_zero_iff.mp (dim.trans small)
    exact ⟨Empty, inferInstance, Basis.empty _, nofun, nofun, nofun, nofun⟩
  let b := Module.finBasis ℤ M
  let i : Fin (Module.finrank ℤ M) := ⟨0, by omega⟩
  let v := b i
  obtain ⟨u, dual⟩ := onto (b.coord i)
  have unit : B u v = 1 := by
    rw [dual, Basis.coord_apply, show v = b i from rfl, Basis.repr_self, Finsupp.single_eq_same]
  have skew (x y : M) : B x y = -B y x := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [map_add, LinearMap.add_apply, alt, zero_add, add_zero] using alt (y + x)
  let q := (B u).prod (B.flip v)
  let j : ℤ × ℤ →ₗ[ℤ] M :=
    (LinearMap.id.smulRight v : ℤ →ₗ[ℤ] M).coprod (LinearMap.id.smulRight u)
  have split (w : ℤ × ℤ) : q (j w) = w := by
    change (B u (w.1 • v + w.2 • u), B (w.1 • v + w.2 • u) v) = w
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, unit, alt, mul_one, mul_zero, zero_add, add_zero, Prod.mk.eta]
  let K := LinearMap.ker q
  have van (z : K) : q z = 0 := z.property
  have uz (z : K) : B u z = 0 := congrArg Prod.fst (van z)
  have zv (z : K) : B z v = 0 := congrArg Prod.snd (van z)
  have vz (z : K) : B v z = 0 := by rw [skew, zv, neg_zero]
  have zu (z : K) : B z u = 0 := by rw [skew, uz, neg_zero]
  let add := j.coprod K.subtype
  have recover (w : (ℤ × ℤ) × K) : q (add w) = w.1 := by
    change q (j w.1 + ↑w.2) = w.1
    rw [map_add, split, van, add_zero]
  have inj : Function.Injective add := by
    rintro ⟨a,x⟩ ⟨c,y⟩ h
    have e : a = c := (recover (a,x)).symm.trans ((congrArg q h).trans (recover (c,y)))
    subst c
    change j a + ↑x = j a + ↑y at h
    exact congrArg (Prod.mk a) (Subtype.ext (add_left_cancel h))
  have sur : Function.Surjective add := by
    intro x
    have hk : x - j (q x) ∈ K := by
      change q (x - j (q x)) = 0
      rw [map_sub, split, sub_self]
    refine ⟨(q x, ⟨_, hk⟩), ?_⟩
    change j (q x) + (x - j (q x)) = x
    rw [add_comm, sub_add_cancel]
  let E := LinearEquiv.ofBijective add ⟨inj, sur⟩
  have atK (z : K) : E (0, z) = ↑z := by
    change j 0 + ↑z = ↑z
    rw [map_zero, zero_add]
  have orth (w : ℤ × ℤ) (z : K) : B (j w) z = 0 := by
    change B (w.1 • v + w.2 • u) z = 0
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, vz, uz,
      smul_zero, add_zero]
  let C := B.compl₁₂ K.subtype K.subtype
  have pair (w : ℤ × ℤ) (x z : K) : B (E (w,x)) z = C x z := by
    change B (j w + ↑x) z = B x z
    rw [map_add, LinearMap.add_apply, orth, zero_add]
  have faithful (z : K) (h : ∀ x, C z x = 0) : z = 0 := by
    apply Subtype.ext
    refine sep z fun m => ?_
    obtain ⟨⟨w,x⟩, rfl⟩ := E.surjective m
    rw [skew, pair]
    change -B x z = 0
    rw [skew, neg_neg]
    exact h x
  have perfect (f : Module.Dual ℤ K) : ∃ x, ∀ z, C x z = f z := by
    obtain ⟨m, hm⟩ := onto (f.comp ((LinearMap.snd ℤ (ℤ × ℤ) K).comp E.symm.toLinearMap))
    obtain ⟨⟨w,x⟩, rfl⟩ := E.surjective m
    refine ⟨x, fun z => ?_⟩
    rw [← pair w, hm]
    change f (E.symm ↑z).2 = f z
    rw [← atK z, E.symm_apply_apply]
  have : Module.Finite ℤ K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
  have : Module.IsTorsionFree ℤ K :=
    Function.Injective.moduleIsTorsionFree K.subtype Subtype.val_injective (fun _ _ => rfl)
  have : Module.Free ℤ K := inferInstance
  have smaller : Module.finrank ℤ K < k := by
    have eq := E.finrank_eq
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, dim] at eq
    omega
  obtain ⟨α, _, d, ll, rr, diag, off⟩ :=
    recBasis _ smaller K rfl C (fun z => alt z) faithful perfect
  let one := Basis.singleton Unit ℤ
  let all := (((one.prod one).prod d).map E).reindex (Equiv.sumSumSumComm Unit Unit α α)
  have first (a : Unit) : all (.inl (.inl a)) = v := by
    rw [show all (.inl (.inl a)) = E ((one a,0),0) by
          simp only [all, Basis.reindex_apply, Basis.map_apply]
          change E (((one.prod one).prod d) (.inl (.inl a))) = _
          simp only [Basis.prod_apply, Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]]
    change one a • v + (0 : ℤ) • u + ((0 : K) : M) = v
    simp only [one, Basis.singleton_apply, one_smul, zero_smul, Submodule.coe_zero, add_zero]
  have second (a : Unit) : all (.inr (.inl a)) = u := by
    simp only [all, Basis.reindex_apply, Basis.map_apply]
    change E (((one.prod one).prod d) (.inl (.inr a))) = u
    simp only [Basis.prod_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      LinearMap.inl_apply, LinearMap.inr_apply]
    change (0 : ℤ) • v + one a • u + ((0 : K) : M) = u
    simp only [one, Basis.singleton_apply, one_smul, zero_smul, Submodule.coe_zero, zero_add,
      add_zero]
  have left (a : α) : all (.inl (.inr a)) = ↑(d (.inl a)) := by
    simp only [all, Basis.reindex_apply, Basis.map_apply]
    change E (((one.prod one).prod d) (.inr (.inl a))) = _
    simp only [Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply, atK]
  have right (a : α) : all (.inr (.inr a)) = ↑(d (.inr a)) := by
    simp only [all, Basis.reindex_apply, Basis.map_apply]
    change E (((one.prod one).prod d) (.inr (.inr a))) = _
    simp only [Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply, atK]
  refine ⟨Unit ⊕ α, inferInstance, all, ?_, ?_, ?_, ?_⟩
  · rintro (a | a) (c | c) <;> simp only [first, left, alt, vz, zv]
    exact ll a c
  · rintro (a | a) (c | c) <;> simp only [second, right, alt, uz, zu]
    exact rr a c
  · rintro (a | a) <;> simp only [first, second, left, right, unit]
    exact diag a
  · rintro (a | a) (c | c) h <;> simp only [first, second, left, right, uz, zv]
    · exact (h (congrArg Sum.inl (Subsingleton.elim a c))).elim
    · exact off a c (fun eq => h (congrArg Sum.inr eq))

end SymplecticNormalFormZ

open SymplecticNormalFormZ Matrix in
theorem _root_.Matrix.exists_transpose_mul_mul_eq_J {n : ℕ} (Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕
  Fin n) ℤ)
    (hQ : Q.transpose = -Q) (hdet : IsUnit Q.det) :
    ∃ P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ, IsUnit P.det ∧
      P.transpose * Q * P = Matrix.J (Fin n) ℤ := by
  classical
  let I := Fin n ⊕ Fin n
  let std := Pi.basisFun ℤ I
  let F := Q.toBilin'
  have eval (x y : I → ℤ) : F x y = (x ᵥ* Q) ⬝ᵥ y := by
    rw [show F x y = x ⬝ᵥ (Q *ᵥ y) from Matrix.toBilin'_apply' _ _ _, dotProduct_mulVec]
  have skew (x y : I → ℤ) : F x y = -F y x := by
    rw [eval, ← Matrix.mulVec_transpose, hQ, Matrix.neg_mulVec, neg_dotProduct,
      dotProduct_comm, show F y x = y ⬝ᵥ (Q *ᵥ x) from Matrix.toBilin'_apply' _ _ _]
  have alternating (x : I → ℤ) : F x x = 0 := by
    have h := skew x x
    omega
  have onto (g : Module.Dual ℤ (I → ℤ)) : ∃ x, ∀ y, F x y = g y := by
    let c : I → ℤ := fun i => g (std i)
    let x := c ᵥ* Q⁻¹
    have eq : F x = g := by
      apply std.ext
      intro i
      rw [eval, show x = c ᵥ* Q⁻¹ from rfl, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul Q hdet,
        Matrix.vecMul_one]
      simp only [c, std, Pi.basisFun_apply, dotProduct_single, mul_one]
    exact ⟨x, fun y => DFunLike.congr_fun eq y⟩
  have nd : F.Nondegenerate := BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr hdet.ne_zero
  obtain ⟨α, _, b, left, right, diag, off⟩ :=
    exists_basis _ (I → ℤ) rfl F alternating nd.1 onto
  have card : Fintype.card α = n := by
    have eq := Module.finrank_eq_card_basis b
    simp only [I, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at eq
    omega
  let s := Fintype.equivFinOfCardEq card
  let d := b.reindex (s.sumCongr s)
  have L (i : Fin n) : d (.inl i) = b (.inl (s.symm i)) := Basis.reindex_apply _ _ _
  have R (i : Fin n) : d (.inr i) = b (.inr (s.symm i)) := Basis.reindex_apply _ _ _
  have cross (i j : Fin n) : F (d (.inr i)) (d (.inl j)) = (1 : Matrix _ _ ℤ) i j := by
    rw [L, R, Matrix.one_apply]
    split
    · subst j
      exact diag _
    · rename_i h
      exact off _ _ (s.symm.injective.ne h)
  refine ⟨std.toMatrix d, ?_, ?_⟩
  · let := std.invertibleToMatrix d
    exact Matrix.isUnit_det_of_invertible _
  · have gram : BilinForm.toMatrix std F = Q := by
      rw [show std = Pi.basisFun ℤ I from rfl, BilinForm.toMatrix_basisFun]
      exact BilinForm.toMatrix'_toBilin' Q
    have changeBasis := BilinForm.toMatrix_mul_basis_toMatrix std d F
    rw [gram] at changeBasis
    rw [changeBasis]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> rw [BilinForm.toMatrix_apply]
    · simp only [L, left, Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
    · rw [skew, cross, Matrix.J, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply,
        Matrix.one_apply, Matrix.one_apply]
      exact congrArg Neg.neg (if_congr (eq_comm (a := j)) rfl rfl)
    · rw [Matrix.J, Matrix.fromBlocks_apply₂₁, cross]
    · simp only [R, right, Matrix.J, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]

end AlgebraicCurves.Foundations.Algebra.Proofs.Matrix_exists_transpose_mul_mul_eq_J
