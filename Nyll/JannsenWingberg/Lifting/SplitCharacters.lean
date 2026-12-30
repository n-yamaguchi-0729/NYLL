/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Tactic.Group
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# Characters over a split quotient

On the inverse image of a subgroup of the quotient, a character is determined by its invariant
restriction to the kernel and its restriction to the section. An invariant kernel character
corresponds to an equivariant homomorphism into the functions on the tame quotient.
-/

@[expose] public section

namespace JannsenWingberg

universe u v w

variable {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {T : Type v} [Group T] [TopologicalSpace T]
  {A : Type w} [CommGroup A] [TopologicalSpace A] [ContinuousMul A]

/-- Characters on the inverse image under a split projection are pairs of an invariant kernel
character and a character of the subgroup in the quotient. -/
def splitCharacterEquiv (π : E →ₜ* T) (s : T →ₜ* E)
    (hs : π.comp s = ContinuousMonoidHom.id T) (J : Subgroup T) :
    (↥(J.comap π.toMonoidHom) →ₜ* A) ≃
      {χ : π.toMonoidHom.ker →ₜ* A //
        ∀ j : J, ∀ x : π.toMonoidHom.ker, χ (MulAut.conjNormal (s j.val) x) = χ x} ×
      (J →ₜ* A) := by
  let E₀ := J.comap π.toMonoidHom
  let P := π.toMonoidHom.ker
  have hs_apply (t : T) : π (s t) = t := DFunLike.congr_fun hs t
  have hP (x : P) : π x.val = 1 := MonoidHom.mem_ker.mp x.property
  have hm : P ≤ E₀ := fun x hx => by
    change π x ∈ J
    rw [show π x = 1 from MonoidHom.mem_ker.mp hx]
    exact J.one_mem
  let m : P →ₜ* E₀ :=
    { toMonoidHom := Subgroup.inclusion hm
      continuous_toFun := continuous_subtypeVal.subtype_mk _ }
  let d : E₀ →ₜ* J :=
    { toMonoidHom := (π.toMonoidHom.comp E₀.subtype).codRestrict J (fun x => x.property)
      continuous_toFun := (π.continuous_toFun.comp continuous_subtypeVal).subtype_mk _ }
  let i : J →ₜ* E₀ :=
    { toMonoidHom := (s.toMonoidHom.comp J.subtype).codRestrict E₀ fun t => by
        change π (s t.val) ∈ J
        rw [hs_apply]
        exact t.property
      continuous_toFun := (s.continuous_toFun.comp continuous_subtypeVal).subtype_mk _ }
  have hd_m (x : P) : d (m x) = 1 := Subtype.ext (hP x)
  have hd_i (t : J) : d (i t) = t := Subtype.ext (hs_apply t.val)
  let n (g : E₀) : P := ⟨g.val * (s (π g.val))⁻¹, MonoidHom.mem_ker.mpr (by
    change π (g.val * (s (π g.val))⁻¹) = 1
    rw [map_mul, map_inv, hs_apply, mul_inv_cancel])⟩
  have hn : Continuous n :=
    (continuous_subtypeVal.mul
      (s.continuous_toFun.comp (π.continuous_toFun.comp continuous_subtypeVal)).inv).subtype_mk _
  have hn_one : n 1 = 1 := Subtype.ext (by
    change (1 : E) * (s (π 1))⁻¹ = 1
    simp only [map_one, inv_one, mul_one])
  have hn_mul (g h : E₀) :
      n (g * h) = n g * MulAut.conjNormal (s (d g).val) (n h) := by
    apply Subtype.ext
    change g.val * h.val * (s (π (g.val * h.val)))⁻¹ =
      (g.val * (s (π g.val))⁻¹) * (s (π g.val) * (h.val * (s (π h.val))⁻¹) * (s (π g.val))⁻¹)
    rw [map_mul, map_mul]
    group
  have hn_m (x : P) : n (m x) = x := Subtype.ext (by
    change x.val * (s (π x.val))⁻¹ = x.val
    rw [hP, map_one, inv_one, mul_one])
  have hn_i (t : J) : n (i t) = 1 := Subtype.ext (by
    change s t.val * (s (π (s t.val)))⁻¹ = 1
    rw [hs_apply, mul_inv_cancel])
  have hRecombine (g : E₀) : m (n g) * i (d g) = g := Subtype.ext (by
    change (g.val * (s (π g.val))⁻¹) * s (π g.val) = g.val
    rw [mul_assoc, inv_mul_cancel, mul_one])
  have hConj (c : E₀ →ₜ* A) (t : J) (x : P) :
      c (m (MulAut.conjNormal (s t.val) x)) = c (m x) := by
    have hConj' : m (MulAut.conjNormal (s t.val) x) = i t * m x * (i t)⁻¹ := Subtype.ext rfl
    rw [hConj', map_mul, map_mul, map_inv, mul_comm (c (i t)), mul_assoc, mul_inv_cancel, mul_one]
  let extend
      (χ : {χ : P →ₜ* A // ∀ t : J, ∀ x : P, χ (MulAut.conjNormal (s t.val) x) = χ x} ×
        (J →ₜ* A)) : E₀ →ₜ* A :=
    { toFun := fun g => χ.1.val (n g) * χ.2 (d g)
      map_one' := by rw [hn_one, map_one, map_one, map_one, mul_one]
      map_mul' g h := by
        rw [hn_mul, map_mul, χ.1.property, map_mul d, map_mul χ.2]
        exact mul_mul_mul_comm _ _ _ _
      continuous_toFun := (χ.1.val.continuous_toFun.comp hn).mul
        (χ.2.continuous_toFun.comp d.continuous_toFun) }
  refine
    { toFun := fun c => (⟨c.comp m, hConj c⟩, c.comp i)
      invFun := extend
      left_inv := ?_
      right_inv := ?_ }
  · intro c
    apply ContinuousMonoidHom.ext
    intro g
    change c (m (n g)) * c (i (d g)) = c g
    rw [← map_mul, hRecombine]
  · intro χ
    apply Prod.ext
    · apply Subtype.ext
      apply ContinuousMonoidHom.ext
      intro x
      change χ.1.val (n (m x)) * χ.2 (d (m x)) = χ.1.val x
      rw [hn_m, hd_m, map_one, mul_one]
    · apply ContinuousMonoidHom.ext
      intro t
      change χ.1.val (n (i t)) * χ.2 (d (i t)) = χ.2 t
      rw [hn_i, hd_i, map_one, one_mul]

/-- Evaluation at `1` identifies right-translation equivariant maps into a function group with
characters fixed by the kernel of the quotient. -/
noncomputable def invariantCharacterEquivRightTranslation
    {P : Type u} [Group P] [TopologicalSpace P] {S : Type v} [Group S]
    {Δ : Type*} [Group Δ] {B : Type w} [Monoid B] [TopologicalSpace B]
    (ρ : S →* MulAut P) (hρ : ∀ t, Continuous (ρ t : P → P))
    (π : S →* Δ) (hπ : Function.Surjective π) :
    {χ : P →ₜ* B // ∀ t : π.ker, ∀ x : P, χ (ρ t.val x) = χ x} ≃
      {ψ : P →ₜ* (Δ → B) // ∀ (t : S) (x : P) (δ : Δ),
        ψ (ρ t x) δ = ψ x (δ * π t)} := by
  let s := hπ.hasRightInverse.choose
  have hs : Function.RightInverse s π := hπ.hasRightInverse.choose_spec
  let I := {χ : P →ₜ* B // ∀ t : π.ker, ∀ x : P, χ (ρ t.val x) = χ x}
  let Q := {ψ : P →ₜ* (Δ → B) // ∀ (t : S) (x : P) (δ : Δ),
    ψ (ρ t x) δ = ψ x (δ * π t)}
  have sameValue (χ : I) {t u : S} (h : π t = π u) (x : P) :
      χ.val (ρ t x) = χ.val (ρ u x) := by
    let n : π.ker := ⟨t * u⁻¹, MonoidHom.mem_ker.mpr (by
      rw [map_mul, map_inv, h, mul_inv_cancel])⟩
    have he := χ.property n (ρ u x)
    change χ.val (ρ (t * u⁻¹) (ρ u x)) = χ.val (ρ u x) at he
    rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel_right] at he
    exact he
  let spread (χ : I) : P →ₜ* (Δ → B) :=
    { toFun := fun x δ => χ.val (ρ (s δ) x)
      map_one' := funext fun δ => by
        change χ.val (ρ (s δ) 1) = 1
        rw [map_one, map_one]
      map_mul' := fun x y => funext fun δ => by
        change χ.val (ρ (s δ) (x * y)) = χ.val (ρ (s δ) x) * χ.val (ρ (s δ) y)
        rw [map_mul, map_mul]
      continuous_toFun := continuous_pi fun δ => χ.val.continuous_toFun.comp (hρ (s δ)) }
  have hspread (χ : I) : ∀ (t : S) (x : P) (δ : Δ),
      spread χ (ρ t x) δ = spread χ x (δ * π t) := by
    intro t x δ
    change χ.val (ρ (s δ) (ρ t x)) = χ.val (ρ (s (δ * π t)) x)
    rw [← MulAut.mul_apply, ← map_mul]
    exact sameValue χ (by rw [map_mul, hs, hs]) x
  let evaluate (ψ : Q) : P →ₜ* B :=
    { toFun := fun x => ψ.val x 1
      map_one' := congrFun (map_one ψ.val) 1
      map_mul' := fun x y => congrFun (map_mul ψ.val x y) 1
      continuous_toFun := (continuous_apply 1).comp ψ.val.continuous_toFun }
  have hevaluate (ψ : Q) : ∀ t : π.ker, ∀ x : P, evaluate ψ (ρ t.val x) = evaluate ψ x := by
    intro t x
    change ψ.val (ρ t.val x) 1 = ψ.val x 1
    rw [ψ.property, MonoidHom.mem_ker.mp t.property, mul_one]
  refine
    { toFun := fun χ => ⟨spread χ, hspread χ⟩
      invFun := fun ψ => ⟨evaluate ψ, hevaluate ψ⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro χ
    apply Subtype.ext
    apply ContinuousMonoidHom.ext
    intro x
    change χ.val (ρ (s 1) x) = χ.val x
    rw [sameValue χ (u := 1) (by rw [hs, map_one π]) x, map_one, MulAut.one_apply]
  · intro ψ
    apply Subtype.ext
    apply ContinuousMonoidHom.ext
    intro x
    funext δ
    change ψ.val (ρ (s δ) x) 1 = ψ.val x δ
    rw [ψ.property, one_mul, hs]

/-- The coordinate indexed by the image of `t` evaluates the character
at the translate by `t`. -/
theorem invariantCharacterEquivRightTranslation_apply
    {P : Type u} [Group P] [TopologicalSpace P] {S : Type v} [Group S]
    {Δ : Type*} [Group Δ] {B : Type w} [Monoid B] [TopologicalSpace B]
    (ρ : S →* MulAut P) (hρ : ∀ t, Continuous (ρ t : P → P))
    (π : S →* Δ) (hπ : Function.Surjective π)
    (χ : {χ : P →ₜ* B // ∀ t : π.ker, ∀ x : P, χ (ρ t.val x) = χ x})
    (t : S) (x : P) :
    (invariantCharacterEquivRightTranslation ρ hρ π hπ χ).val x (π t) = χ.val (ρ t x) := by
  let e := invariantCharacterEquivRightTranslation (B := B) ρ hρ π hπ
  let ψ := e χ
  have hEval : ψ.val (ρ t x) 1 = χ.val (ρ t x) :=
    congrArg (fun f => f.val (ρ t x)) (e.symm_apply_apply χ)
  have hTranslate : ψ.val (ρ t x) 1 = ψ.val x (π t) := by
    simpa only [one_mul] using ψ.property t x 1
  exact hTranslate.symm.trans hEval

end JannsenWingberg
