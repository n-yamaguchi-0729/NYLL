/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RepresentationTheory.Basic
public import Nyll.ProCGroups.ProP.ContinuousH1

/-! # The section conjugation action on degree-one classes -/

@[expose] public section

namespace JannsenWingberg

open ClassFieldTower.ProP

universe u v

variable {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {T : Type v} [Group T] [TopologicalSpace T] (p : ℕ)
  (π : E →ₜ* T) (s : T →ₜ* E) (hs : π.comp s = ContinuousMonoidHom.id T)
  (J : Subgroup T) [J.Normal]

attribute [local instance] continuousH1ZModModule

/-- The quotient by a tame level acts on the degree-one classes of its
preimage by pullback along inverse conjugation by the chosen section. -/
def sectionConjugationH1 :
    Representation (ZMod p) (T ⧸ J)
      (ContinuousH1ZMod (p := p) (G := J.comap π.toMonoidHom)) := by
  let Γ := J.comap π.toMonoidHom
  let H := ContinuousH1ZMod (p := p) (G := Γ)
  let a : T →* MulAut Γ := MulAut.conjNormal.comp s.toMonoidHom
  let pull (t : T) : ContinuousAddMonoidHom (Additive Γ) (Additive Γ) :=
    { toAddMonoidHom := (a t⁻¹).toMonoidHom.toAdditive
      continuous_toFun :=
        ((continuous_const.mul continuous_subtypeVal).mul continuous_const).subtype_mk _ }
  let transform (t : T) : Module.End (ZMod p) H :=
    ({ toFun := fun c => c.comp (pull t)
       map_zero' := rfl
       map_add' := fun _ _ => rfl } : H →+ H).toZModLinearMap p
  let act : T →* Module.End (ZMod p) H :=
    { toFun := transform
      map_one' := LinearMap.ext fun c => ContinuousAddMonoidHom.ext fun x => by
        change c (Additive.ofMul (a (1 : T)⁻¹ x.toMul)) = c x
        rw [inv_one, map_one, MulAut.one_apply]
        rfl
      map_mul' t u := LinearMap.ext fun c => ContinuousAddMonoidHom.ext fun x => by
        change c (Additive.ofMul (a (t * u)⁻¹ x.toMul)) =
          c (Additive.ofMul (a u⁻¹ (a t⁻¹ x.toMul)))
        rw [mul_inv_rev, map_mul, MulAut.mul_apply] }
  have hKill (t : T) (ht : t ∈ J) : act t = 1 := by
    apply LinearMap.ext
    intro c
    apply ContinuousAddMonoidHom.ext
    intro x
    have ht' : s t⁻¹ ∈ Γ := by
      change π (s t⁻¹) ∈ J
      rw [show π (s t⁻¹) = t⁻¹ from DFunLike.congr_fun hs t⁻¹]
      exact J.inv_mem ht
    let y : Additive Γ := Additive.ofMul ⟨s t⁻¹, ht'⟩
    change c (y + x + -y) = c x
    rw [map_add, map_add, map_neg, add_right_comm, add_neg_cancel, zero_add]
  exact QuotientGroup.lift J act hKill

/-- At the class of (t), the quotient action evaluates the given character
at conjugation by the lift of (t^{-1}). -/
theorem sectionConjugationH1_apply (t : T)
    (c : ContinuousH1ZMod (p := p) (G := J.comap π.toMonoidHom))
    (x : J.comap π.toMonoidHom) :
    ((sectionConjugationH1 p π s hs J (QuotientGroup.mk' J t)) c) (Additive.ofMul x) =
      c (Additive.ofMul (MulAut.conjNormal (s t⁻¹) x)) := rfl

end JannsenWingberg
