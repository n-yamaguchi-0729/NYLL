/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Topology.AbsoluteGaloisSolvableSlimness
public import Nyll.GaloisCohomology.FieldTheory.AbFaithfulness.Subpadic
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.FieldTheory.Galois.Profinite

/-!
# Slim solvable Galois quotients of sub-p-adic fields
-/

@[expose] public section

namespace AbFaithfulness

open ProCGroups.FiniteStepSolvableQuotients

universe u v

/-- Every field embedding into a finitely generated extension
of Q_p has slim finite-step solvable absolute Galois quotients. -/
theorem subpadic_finiteStepSolvable_slim
    (p : ℕ) [Fact p.Prime] (K : Type u) (E : Type v)
    [Field K] [Field E] [Algebra (Padic p) E] [Algebra.EssFiniteType (Padic p) E]
    (f : K →+* E) :
    ∀ m : ℕ, 2 ≤ m → IsSlim (MaxSolvQuot Gal(AlgebraicClosure K/K) m) := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap (Padic p) E).injective
  have : CharZero K := charZero_of_inj_zero (fun n hn => by
    apply (Nat.cast_eq_zero (R := E)).mp
    rw [← map_natCast f n, hn, map_zero])
  obtain ⟨hfaith, hroots⟩ := subpadic_isAbFaithful_and_finite_roots p K E f
  apply absoluteGalois_finiteStepSolvable_slim_of_roots_and_artinSchreier K hfaith
  · intro L hL ℓ hℓ _
    have : FiniteDimensional K L := hL
    have : Fact ℓ.Prime := ⟨hℓ⟩
    exact hroots L ℓ
  · intro hchar
    exact (hchar ringChar.eq_zero).elim

end AbFaithfulness
