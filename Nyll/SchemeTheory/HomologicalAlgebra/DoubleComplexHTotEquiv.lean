/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Nyll.SchemeTheory.Cohomology.Sheaves.DoubleComplex
import Nyll.SchemeTheory.HomologicalAlgebra.LinearCochainEquiv

/-! # Transport of total cohomology -/

@[expose] public section

universe u

namespace DoubleComplex

/-- A degreewise equivalence of total complexes induces the corresponding equivalence on the
classes of total cocycles. -/
theorem exists_HTot_equiv_of_total_equiv
    {R : Type u} [CommRing R] {D D' : Bounded R} (e : ∀ i, Tot D i ≃ₗ[R] Tot D' i)
    (he : ∀ i x, dTot D' i (e i x) = e (i + 1) (dTot D i x)) (n : ℕ) :
    ∃ E : HTot D n ≃ₗ[R] HTot D' n, ∀ c : LinearMap.ker (dTot D n),
      ∃ hc : e n (c : Tot D n) ∈ LinearMap.ker (dTot D' n),
        E (Submodule.Quotient.mk c) = Submodule.Quotient.mk ⟨_, hc⟩ := by
  let eker := LinearEquiv.cochainKernelEquiv (dTot D) (dTot D') e (fun i x => (he i x).symm)
  have hboundary (i : ℕ) : (HTotB D i).map (eker i).toLinearMap = HTotB D' i := by
    cases i with
    | zero => exact Submodule.map_bot _
    | succ i => exact LinearEquiv.cochain_map_boundaries (dTot D) (dTot D') e (fun j x =>
      (he j x).symm) i
  exact ⟨Submodule.Quotient.equiv _ _ (eker n) (hboundary n), fun c => ⟨(eker n c).property, rfl⟩⟩

theorem exists_HTot_equiv_of_levelwise_equiv_pinned
    {R : Type u} [CommRing R] (D D' : DoubleComplex.Bounded R)
    (e : ∀ p q : ℕ, D.C p q ≃ₗ[R] D'.C p q)
    (hH : ∀ (p q : ℕ) (x : D.C p q), e (p + 1) q (D.dH p q x) = D'.dH p q (e p q x))
    (hV : ∀ (p q : ℕ) (x : D.C p q), e p (q + 1) (D.dV p q x) = D'.dV p q (e p q x))
    (n : ℕ) :
    ∃ E : DoubleComplex.HTot D n ≃ₗ[R] DoubleComplex.HTot D' n,
      ∀ c : ↥(LinearMap.ker (DoubleComplex.dTot D n)),
        ∃ hc : (fun i : DoubleComplex.Diag n => e i.val.1 i.val.2 (c.val i)) ∈ LinearMap.ker
          (DoubleComplex.dTot D' n),
          E (Submodule.Quotient.mk c) = Submodule.Quotient.mk ⟨_, hc⟩ := by
  let T (k : ℕ) : Tot D k ≃ₗ[R] Tot D' k :=
    LinearEquiv.piCongrRight fun i : Diag k => e i.val.1 i.val.2
  refine exists_HTot_equiv_of_total_equiv (D := D) (D' := D') T ?_ n
  intro k x
  funext i
  have horizontal : dTotH D' i (T k x) = e i.val.1 i.val.2 (dTotH D i x) := by
    obtain ⟨⟨a, b⟩, hi⟩ := i
    cases a with
    | zero => exact (map_zero (e 0 b)).symm
    | succ a => exact (hH a b (x ⟨(a, b), by omega⟩)).symm
  have vertical : dTotV D' i (T k x) = e i.val.1 i.val.2 (dTotV D i x) := by
    obtain ⟨⟨a, b⟩, hi⟩ := i
    cases b with
    | zero => exact (map_zero (e a 0)).symm
    | succ b => exact (hV a b (x ⟨(a, b), by omega⟩)).symm
  change dTotH D' i (T k x) + (-1 : ℤ) ^ i.val.1 • dTotV D' i (T k x) =
    e i.val.1 i.val.2 (dTotH D i x + (-1 : ℤ) ^ i.val.1 • dTotV D i x)
  rw [horizontal, vertical, map_add, map_zsmul]

end DoubleComplex
