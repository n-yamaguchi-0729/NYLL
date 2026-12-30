/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.RingTheory.AdicCompletion.CompletionMap
public import StacksFrontier.RingTheory.AdicCompletion.IntersectionOfMaximalIdeals
public import StacksFrontier.RingTheory.AdicCompletion.PermanenceOfProperties

/-! # Ring equivalences on adic completions -/

@[expose] public section

noncomputable section

namespace AdicCompletion

universe u v

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
  (I : Ideal R) (J : Ideal S) (e : R ≃+* S) (he : I.map e.toRingHom = J)

include he in
/-- A ring equivalence carrying one ideal onto the other transports actual completions. -/
theorem exists_ringEquivOfIdealMap :
    ∃ E : AdicCompletion I R ≃+* AdicCompletion J S,
      ∀ x : R, E (of I R x) = of J S (e x) := by
  have hquot (n : ℕ) : Function.Bijective
      (Ideal.quotientMap ((I ^ n).map e.toRingHom) e.toRingHom Ideal.le_comap_map) :=
    (Ideal.quotientEquiv (I ^ n) ((I ^ n).map e.toRingHom) e rfl).bijective
  have hbij := Stacks.AdicCompletion.adicCompletionMap_bijective_of_map_eq e.toRingHom I J he
    (Stacks.AdicCompletion.adicCompletionMap_bijective_of_quotientMap_bijective e.toRingHom I hquot)
  refine ⟨RingEquiv.ofBijective (adicCompletionMap e.toRingHom I J he.le) hbij, fun x => ?_⟩
  have hx := DFunLike.congr_fun (adicCompletionMap_comp_algebraMap e.toRingHom I J he.le) x
  change adicCompletionMap e.toRingHom I J he.le (algebraMap R (AdicCompletion I R) x) =
    algebraMap S (AdicCompletion J S) (e x) at hx
  simpa only [algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] using! hx

end AdicCompletion
