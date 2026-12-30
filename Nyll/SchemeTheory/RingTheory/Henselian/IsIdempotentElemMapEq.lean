/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Henselian.UniqueIsIdempotentElemMkEq
import StacksFrontier.RingTheory.Henselian.FiniteType.Basic.ProductOfLocalRings

/-! Images of idempotent lifts. -/

@[expose] public section

universe u v

/-- A closed fibre idempotent lifts to a finite algebra over a henselian local ring. -/
theorem HenselianLocalRing.exists_isIdempotentElem_map_eq_of_module_finite
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    {B : Type v} [CommRing B] [Algebra R B] [Module.Finite R B]
    (e₀ : B ⧸ Ideal.map (algebraMap R B) (IsLocalRing.maximalIdeal R)) (he₀ : IsIdempotentElem e₀) :
    ∃ e : B, IsIdempotentElem e ∧
      Ideal.Quotient.mk (Ideal.map (algebraMap R B) (IsLocalRing.maximalIdeal R)) e = e₀ :=
  (HenselianLocalRing.existsUnique_isIdempotentElem_mk_eq_of_moduleFinite e₀ he₀).exists

/-- A nonzero finite algebra over a henselian local ring is local if its idempotents
are zero and one. -/
theorem HenselianLocalRing.isLocalRing_of_moduleFinite_of_trivial_idempotents
    (R B : Type u) [CommRing R] [HenselianLocalRing R]
    [CommRing B] [Algebra R B] [Module.Finite R B] [Nontrivial B]
    (h : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1) : IsLocalRing B := by
  obtain ⟨n, e, he, hlocal⟩ := exists_completeOrthogonalIdempotents_lift.{u, u} R B
  have hone : ∃ i, e i = 1 := by
    by_contra hnone
    have hzero (i : Fin n) : e i = 0 :=
      (h (e i) (he.idem i)).resolve_right (fun hi => hnone ⟨i, hi⟩)
    exact zero_ne_one (by simpa only [hzero, Finset.sum_const_zero] using he.complete)
  obtain ⟨i, hi⟩ := hone
  have : IsLocalRing (B ⧸ Ideal.span {1 - e i}) := hlocal i
  have hspan : Ideal.span ({1 - e i} : Set B) = ⊥ := by
    rw [hi, sub_self, Ideal.span_singleton_zero]
  let q := (Ideal.quotEquivOfEq hspan).trans (RingEquiv.quotientBot B)
  exact IsLocalRing.of_surjective' q.toRingHom q.surjective
