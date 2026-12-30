/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.FiniteCyclicCarry
public import Nyll.JannsenWingberg.Tame.SplitTameStages

/-! # A degree refinement of the finite factorial tame stage -/

@[expose] public section

namespace JannsenWingberg.TamePresentation

private theorem hom_from_zmod_ext {n : ℕ} [NeZero n] {H : Type*} [Monoid H]
    {f g : Multiplicative (ZMod n) →* H}
    (h : f (Multiplicative.ofAdd (1 : ZMod n)) = g (Multiplicative.ofAdd (1 : ZMod n))) :
    f = g := by
  apply MonoidHom.ext
  intro x
  have hx : (Multiplicative.ofAdd (1 : ZMod n)) ^ x.toAdd.val = x := by
    apply Multiplicative.ext
    change x.toAdd.val • (1 : ZMod n) = x.toAdd
    rw [nsmul_one, ZMod.natCast_zmod_val]
  exact (congrArg f hx).symm.trans ((map_pow f _ _).trans
    ((congrArg (· ^ x.toAdd.val) h).trans ((map_pow g _ _).symm.trans (congrArg g hx))))

/-- Refine the factorial split tame stage by multiplying its degree period by `Q`,
preserving its inertia factor. The map to the original stage reduces the degree coordinate. -/
theorem exists_stage_degree_refinement {q M Q : ℕ} (hq : 1 < q) (hM : 0 < M) (hQ : 0 < Q)
    (m : ℕ) :
    let e := inertiaPeriod q M m
    let f := frobeniusPeriod M m
    ∃ (hf' : 0 < f * Q) (h' : (q : ZMod e) ^ (f * Q) = 1),
      let T := Multiplicative (ZMod e) ⋊[finiteFrobeniusAction hf' h']
        Multiplicative (ZMod (f * Q))
      let : TopologicalSpace T := ⊥
      ∃ (a : Carrier q →ₜ* T) (κ : T →ₜ* Stage q M m)
        (v : Stage q M m ≃ Multiplicative (ZMod e) × Fin f),
        Function.Surjective a ∧ κ.comp a = stageProjection q M m ∧
        (a (sigma q)).right = Multiplicative.ofAdd (1 : ZMod (f * Q)) ∧
        (a (tau q)).right = 1 ∧
        ∀ (t : T) (z : Stage q M m),
          (v (z * κ t)).2 = unramifiedShift f Q t.right.toAdd (v z).2 := by
  intro e f
  have he : 0 < e := inertiaPeriod_pos hq hM m
  obtain ⟨hf, h, v₀, hv₀σ, hv₀τ⟩ := exists_stage_marked_mulEquiv_split hq hM m
  have hf' : 0 < f * Q := Nat.mul_pos hf hQ
  have h' : (q : ZMod e) ^ (f * Q) = 1 := by rw [pow_mul, h, one_pow]
  let : NeZero e := ⟨he.ne'⟩
  let : NeZero f := ⟨hf.ne'⟩
  let : NeZero (f * Q) := ⟨hf'.ne'⟩
  let D := Multiplicative (ZMod e) ⋊[finiteFrobeniusAction hf h] Multiplicative (ZMod f)
  let T := Multiplicative (ZMod e) ⋊[finiteFrobeniusAction hf' h'] Multiplicative (ZMod (f * Q))
  let : TopologicalSpace T := ⊥
  let : DiscreteTopology T := ⟨rfl⟩
  obtain ⟨a, ha, haσ, haτ⟩ := exists_split_tame_quotient hf' h'
  let red := ZMod.castHom (dvd_mul_right f Q) (ZMod f)
  let r := AddMonoidHom.toMultiplicative red.toAddMonoidHom
  have hrOne : r (Multiplicative.ofAdd (1 : ZMod (f * Q))) =
      Multiplicative.ofAdd (1 : ZMod f) := congrArg Multiplicative.ofAdd red.map_one
  have hρ : (finiteFrobeniusAction hf h).comp r = finiteFrobeniusAction hf' h' := by
    apply hom_from_zmod_ext
    rw [MonoidHom.comp_apply, hrOne]
    apply MulEquiv.ext
    have hGen : (finiteFrobeniusAction hf h (Multiplicative.ofAdd (1 : ZMod f))).toMonoidHom =
        (finiteFrobeniusAction hf' h'
          (Multiplicative.ofAdd (1 : ZMod (f * Q)))).toMonoidHom := by
      apply hom_from_zmod_ext
      exact (finiteFrobeniusAction_generator hf h).trans
        (finiteFrobeniusAction_generator hf' h').symm
    intro x
    exact DFunLike.congr_fun hGen x
  have hAct (g : Multiplicative (ZMod (f * Q))) :
      (MonoidHom.id (Multiplicative (ZMod e))).comp (finiteFrobeniusAction hf' h' g).toMonoidHom =
      (finiteFrobeniusAction hf h (r g)).toMonoidHom.comp (MonoidHom.id _) := by
    apply MonoidHom.ext
    intro x
    change finiteFrobeniusAction hf' h' g x = finiteFrobeniusAction hf h (r g) x
    exact DFunLike.congr_fun (DFunLike.congr_fun hρ g).symm x
  let m₀ : T →* D := SemidirectProduct.map (MonoidHom.id _) r hAct
  let κ : T →ₜ* Stage q M m := ⟨v₀.symm.toMonoidHom.comp m₀, continuous_of_discreteTopology⟩
  have hκ : κ.comp a = stageProjection q M m := by
    apply hom_ext
    · change v₀.symm (m₀ (a (sigma q))) = stageProjection q M m (sigma q)
      rw [haσ]
      apply v₀.injective
      rw [v₀.apply_symm_apply, hv₀σ]
      change SemidirectProduct.inr (r (Multiplicative.ofAdd (1 : ZMod (f * Q)))) = _
      rw [hrOne]
    · change v₀.symm (m₀ (a (tau q))) = stageProjection q M m (tau q)
      rw [haτ]
      apply v₀.injective
      rw [v₀.apply_symm_apply, hv₀τ]
      change (⟨Multiplicative.ofAdd (1 : ZMod e), r 1⟩ : D) = SemidirectProduct.inl _
      rw [map_one r]
      rfl
  let j : Multiplicative (ZMod f) ≃ Fin f :=
    { toFun := fun x => ⟨x.toAdd.val, x.toAdd.val_lt⟩
      invFun := fun i => Multiplicative.ofAdd (i.val : ZMod f)
      left_inv := fun x => Multiplicative.ext (ZMod.natCast_zmod_val x.toAdd)
      right_inv := fun i => Fin.ext (by
        change (i.val : ZMod f).val = i.val
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]) }
  let v := v₀.toEquiv.trans (SemidirectProduct.equivProd.trans (Equiv.prodCongr (Equiv.refl _) j))
  refine ⟨hf', h', a, κ, v, ha, hκ, ?_, ?_, ?_⟩
  · rw [haσ]
    rfl
  · rw [haτ]
    rfl
  · intro t z
    apply Fin.ext
    change (v₀ (z * κ t)).right.toAdd.val = ((v₀ z).right.toAdd.val + t.right.toAdd.val) % f
    rw [map_mul, SemidirectProduct.mul_right]
    have ht : v₀ (κ t) = m₀ t := v₀.apply_symm_apply _
    rw [ht]
    change ((v₀ z).right.toAdd + red t.right.toAdd).val =
      ((v₀ z).right.toAdd.val + t.right.toAdd.val) % f
    rw [ZMod.val_add, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast, Nat.add_mod_mod]

end JannsenWingberg.TamePresentation
