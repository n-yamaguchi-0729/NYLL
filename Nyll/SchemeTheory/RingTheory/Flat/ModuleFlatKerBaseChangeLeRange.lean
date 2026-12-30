/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Nyll.SchemeTheory.RingTheory.Flat.ModuleFlatKerLeRangeIsMaximalKerBaseChangeQuotientLeRange
import StacksFrontier.Algebra.Module.FlatComplexBaseChange

/-!
# Exactness after base change from the closed fibre of a local ring
-/

@[expose] public section

universe u

theorem Module.Flat.ker_baseChange_le_range_of_forall_ker_baseChange_residueField_le_range
    {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module.Flat R (C i)]
    (d : ∀ i, C i →ₗ[R] C (i + 1)) (hdd : ∀ i, d (i + 1) ∘ₗ d i = 0)
    (n : ℕ) (hbd : ∀ i, n ≤ i → Subsingleton (C i))
    (hfin : ∀ i, Module.Finite R
      (LinearMap.ker (d (i + 1)) ⧸ (LinearMap.range (d i)).comap (LinearMap.ker (d (i +
        1))).subtype))
    (hfib : ∀ i : ℕ,
      LinearMap.ker ((d (i + 1)).baseChange (IsLocalRing.ResidueField R)) ≤
        LinearMap.range ((d i).baseChange (IsLocalRing.ResidueField R))) :
    (∀ i : ℕ, LinearMap.ker (d (i + 1)) ≤ LinearMap.range (d i)) ∧
      ∀ (K : Type u) [Field K] [Algebra R K] (i : ℕ),
        LinearMap.ker ((d (i + 1)).baseChange K) ≤ LinearMap.range ((d i).baseChange K) := by
  have hMaximal (m : Ideal R) [hm : m.IsMaximal] (i : ℕ) :
      LinearMap.ker ((d (i + 1)).baseChange (R ⧸ m)) ≤
        LinearMap.range ((d i).baseChange (R ⧸ m)) := by
    rw [IsLocalRing.eq_maximalIdeal hm]
    exact hfib i
  have hExact (i : ℕ) : Function.Exact (d i) (d (i + 1)) :=
    LinearMap.exact_of_comp_eq_zero_of_ker_le_range (hdd i)
      (Module.Flat.ker_le_range_of_forall_isMaximal_ker_baseChange_quotient_le_range
        C d hdd n hbd hfin hMaximal i)
  have hUniversal := StacksDraft.FlatComplex.universallyExact.{u, u, u} d n
    (fun i hi => hbd i hi.le) 0 (fun i _ => hExact i)
  exact ⟨fun i => (LinearMap.exact_iff.mp (hExact i)).le, fun K _ _ i =>
    (LinearMap.exact_iff.mp ((hUniversal.2 K).1 i i.zero_le)).le⟩
