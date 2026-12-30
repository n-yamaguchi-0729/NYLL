/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomNatCardLeFinrankFinite
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! # Point count of a divisor -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

theorem card_le_of_subset_support
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} {r : ℕ} {k : Type u} [Field k] {x : Spec (CommRingCat.of k) ⟶ S}
    (D : RelEffCartierDiv f r x) (F : Finset ↥(pullback f x)) (hF : ∀ z ∈ F, z ∈ D.I.support) :
    F.card ≤ r := by
  let q := D.I.subschemeι ≫ pullback.snd f x
  let t : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k
  have : IsFinite q := D.isFinite
  have : Finite ↥D.I.subscheme := Set.finite_univ_iff.mp
    ((q.finite_preimage_singleton t).subset fun z _ => Subsingleton.elim (q z) t)
  have lift : ∀ a : F, ∃ z, D.I.subschemeι z = a.val :=
    fun a => D.I.range_subschemeι.ge (hF a a.property)
  have inj : Function.Injective (fun a : F => (lift a).choose) := by
    intro a b hab
    apply Subtype.ext
    exact (lift a).choose_spec.symm.trans
      ((congrArg D.I.subschemeι hab).trans (lift b).choose_spec)
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact (Nat.card_le_card_of_injective _ inj).trans
    ((q.natCard_le_finrank_of_isFinite t).trans_eq (D.finrank_eq t))

end AlgebraicGeometry.RelEffCartierDiv
