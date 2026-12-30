/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.ReesAlgebra
public import StacksFrontier.RingTheory.AdicCompletion.NoetherianRing.CompleteNoetherian

/-!
# Noetherianity of the residual Rees algebra and finite approximation

Suppose `I` is finitely generated and `R/I` is Noetherian. The quotient of
the Rees algebra by its extended coefficient ideal is of finite type over
`R/I`, hence Noetherian. For every ideal `J`, finitely many homogeneous
initial forms therefore control all its adic orders.

The construction below selects actual elements of `J` and proves a uniform
bound on the orders of coefficients needed to improve an approximation by
one degree. No Noetherianity of `R` or closedness of `J` is assumed. This is
the algebraic part of the proof of Stacks, Tag 05GH.
-/

@[expose] public section

noncomputable section

universe u

namespace AdicCompletion

namespace NoetherianCriterion

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- A finitely generated coefficient ideal and a Noetherian quotient make
the residual Rees algebra Noetherian, without assuming the original ring
is Noetherian. -/
theorem residualRees_isNoetherianRing (hI : I.FG) [IsNoetherianRing (R ⧸ I)] :
    IsNoetherianRing
      ((reesAlgebra I) ⧸ I.map (algebraMap R (reesAlgebra I))) := by
  let S := reesAlgebra I
  let K : Ideal S := I.map (algebraMap R S)
  let G := S ⧸ K
  have : Algebra.FiniteType R S := ⟨(reesAlgebra I).fg_top.mpr (reesAlgebra.fg hI)⟩
  have : Algebra.FiniteType R G :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ R K) Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType (R ⧸ I) G :=
    Algebra.FiniteType.of_restrictScalars_finiteType R (R ⧸ I) G
  exact Algebra.FiniteType.isNoetherianRing (R ⧸ I) G

/-- Finitely many actual elements of any ideal improve every adic
approximation. The coefficient bound depends only on the chosen family,
and is uniform over all elements and adic orders. -/
theorem exists_finite_approximation (hI : I.FG) [IsNoetherianRing (R ⧸ I)] (J : Ideal R) :
    ∃ (r : ℕ) (g : Fin r → R) (c : ℕ),
      (∀ i, g i ∈ J) ∧
      ∀ (n : ℕ) (x : R), x ∈ J → x ∈ I ^ n →
        ∃ a : Fin r → R, (∀ i, a i ∈ I ^ (n - c)) ∧
          x - ∑ i, a i * g i ∈ I ^ (n + 1) := by
  obtain ⟨r, g, d, hgJ, _, happrox⟩ := exists_leading_generators R I hI inferInstance J
  let c : ℕ := Finset.univ.sup d
  have hd : ∀ i, d i ≤ c := fun i => Finset.le_sup (Finset.mem_univ i)
  refine ⟨r, g, c, hgJ, fun n x hxJ hxI => ?_⟩
  obtain ⟨a, ha, hax⟩ := happrox n x hxJ hxI
  refine ⟨a, fun i => ?_, hax⟩
  exact Ideal.pow_le_pow_right (Nat.sub_le_sub_left (hd i) n) (ha i)

end NoetherianCriterion

end AdicCompletion
