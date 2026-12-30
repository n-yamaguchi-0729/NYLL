/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Tame.SplitTameStages

/-! # The actual cyclic inertia subgroup of a factorial tame stage -/

public section

noncomputable section

namespace JannsenWingberg.TamePresentation

/-- The specified factorial tame quotient has a normal inertia subgroup
containing its marked inertia generator, with the actual prescribed order. -/
theorem exists_stage_inertia_subgroup {q M : ℕ} (hq : 1 < q) (hM : 0 < M) (m : ℕ) :
    ∃ N : Subgroup (Stage q M m), N.Normal ∧
      stageProjection q M m (tau q) ∈ N ∧ Nat.card N = inertiaPeriod q M m := by
  obtain ⟨hf, h, a, _, hτ⟩ := exists_stage_marked_mulEquiv_split hq hM m
  let e := inertiaPeriod q M m
  let f := frobeniusPeriod M m
  let D := Multiplicative (ZMod e) ⋊[finiteFrobeniusAction hf h] Multiplicative (ZMod f)
  let d : Stage q M m →* Multiplicative (ZMod f) :=
    (SemidirectProduct.rightHom : D →* Multiplicative (ZMod f)).comp a.toMonoidHom
  let N : Subgroup (Stage q M m) := d.ker
  have hRight (x : N) : (a x.val).right = 1 := x.property
  let c : N ≃ Multiplicative (ZMod e) :=
    { toFun := fun x => (a x.val).left
      invFun := fun z => ⟨a.symm (SemidirectProduct.inl z), by
        change (a (a.symm (SemidirectProduct.inl z))).right = 1
        rw [a.apply_symm_apply]
        rfl⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply a.injective
        change a (a.symm (SemidirectProduct.inl (a x.val).left)) = a x.val
        rw [a.apply_symm_apply]
        apply SemidirectProduct.ext
        · rfl
        · exact (hRight x).symm
      right_inv := fun z => by
        change (a (a.symm (SemidirectProduct.inl z))).left = z
        rw [a.apply_symm_apply]
        rfl }
  refine ⟨N, inferInstance, ?_, ?_⟩
  · change (a (stageProjection q M m (tau q))).right = 1
    rw [hτ]
    rfl
  · exact (Nat.card_congr c).trans (Nat.card_zmod e)

end JannsenWingberg.TamePresentation
