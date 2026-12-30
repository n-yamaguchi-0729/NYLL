/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Inseparable.FiniteType

/-!
# Simultaneous specialization in the ground field

The preservation of Hilbert points allows all parameters to be taken in
the ground field, even after a finitely generated extension followed by
an algebraic extension of finite separable degree.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Every separable Hilbert set over the top of the tower has a point
with all coordinates in the Hilbertian ground field. Either step of
the tower can be trivial. -/
theorem IsHilbertian.finiteType_specialization (hK : IsHilbertian K)
    (A : Type*) [Field A] [Algebra K A] [Algebra A L] [IsScalarTower K A L]
    [Algebra.EssFiniteType K A] [Algebra.IsAlgebraic A L]
    (h : Field.sepDegree A L < Cardinal.aleph0) {ι : Type} [Finite ι]
    (s : Finset (Polynomial (MvPolynomial ι L))) (q : MvPolynomial ι L) (hq : q ≠ 0)
    (hs : ∀ p ∈ s,
      Irreducible (p.map (algebraMap _ (FractionRing (MvPolynomial ι L)))) ∧
        (p.map (algebraMap _ (FractionRing (MvPolynomial ι L)))).Separable) :
    ∃ a : ι → K, algebraMap K L ∘ a ∈ hilbertSet s q := by
  have : Infinite K := hK.infinite
  obtain ⟨D, hx⟩ := hK.exists_hilbertPoint ι
  have hy := (hx.finiteType A).finite_sepDegree L h
  have he : germMap (K := A) (E := L) D ∘ (germMap (K := K) D ∘ germTuple D id) =
      germMap (K := K) D ∘ germTuple D id := funext fun i ↦ germMap_tower (L := A) D _
  rw [he, germMap_tuple] at hy
  exact (hy.eventually_mem_hilbertSet s q hq hs).exists

end HilbertianFields
