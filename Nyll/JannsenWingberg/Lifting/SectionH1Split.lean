/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RepresentationTheory.Intertwining
public import Nyll.JannsenWingberg.Lifting.SectionH1Action
import Nyll.JannsenWingberg.Lifting.FirstLayerH1

/-! # Equivariant splitting of the first degree-one module -/

public section

namespace JannsenWingberg

open ClassFieldTower.ProP

universe u v w

variable {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {T : Type v} [Group T] [TopologicalSpace T]
  {W : Type w} [CommGroup W] [TopologicalSpace W] [DiscreteTopology W]

attribute [local instance] continuousH1ZModModule

/-- If the tame characters form a single invariant line, then the first
degree-one representation splits as that line and the dual of the wild image.
The first factor consists exactly of the characters killing the marked inertia. -/
theorem exists_sectionH1Equiv_trivial_prod_dual (p : ℕ) [Module (ZMod p) (Additive W)]
    (π : E →ₜ* T) (s : T →ₜ* E) (hs : π.comp s = ContinuousMonoidHom.id T)
    (J : Subgroup T) [J.Normal] (F : Subgroup E) (I₀ : Subgroup T)
    (hF : F = (closedPowerCommutator p (J.comap π.toMonoidHom)).map
        (J.comap π.toMonoidHom).subtype)
    (r : π.toMonoidHom.ker →ₜ* W) (hr : Function.Surjective r)
    (hKer : ∀ x : π.toMonoidHom.ker, r x = 1 → (x : E) ∈ F)
    (ρ : Representation (ZMod p) (T ⧸ J) (Additive W))
    (hρ : ∀ t x, ρ (QuotientGroup.mk' J t) (Additive.ofMul (r x)) =
      Additive.ofMul (r (MulAut.conjNormal (s t) x)))
    (eJ : ContinuousH1ZMod (p := p) (G := J) ≃ₗ[ZMod p] ZMod p)
    (hJinv : ∀ t (j : J) (c : ContinuousH1ZMod (p := p) (G := J)),
      c (Additive.ofMul (MulAut.conjNormal t j)) = c (Additive.ofMul j))
    (hJinertia : ∀ (j : J), j.val ∈ I₀ → ∀ c : ContinuousH1ZMod (p := p) (G := J),
      c (Additive.ofMul j) = 0) :
    let Γ := J.comap π.toMonoidHom
    let H := ContinuousH1ZMod (p := p) (G := Γ)
    let ρH := sectionConjugationH1 p π s hs J
    let ρ₀ := (Representation.trivial (ZMod p) (T ⧸ J) (ZMod p)).prod ρ.dual
    ∃ eH : ρH.Equiv ρ₀, ∀ c : H,
      (eH c).2 = 0 ↔ ∀ g : Γ, π (g : E) ∈ I₀ → c (Additive.ofMul g) = 0 := by
  intro Γ H ρH ρ₀
  let κ := QuotientGroup.mk' J
  let P := π.toMonoidHom.ker
  let Hd := Module.Dual (ZMod p) (Additive W)
  have hTriv (j : J) (x : P) : r (MulAut.conjNormal (s j.val) x) = r x := by
    apply Additive.ofMul.injective
    have hj : κ j.val = 1 := (QuotientGroup.eq_one_iff j.val).mpr j.property
    have hi : ρ (κ j.val) = 1 := (congrArg ρ hj).trans (map_one ρ)
    exact (hρ j.val x).symm.trans (DFunLike.congr_fun hi (Additive.ofMul (r x)))
  obtain ⟨e₀, hWildEval₀, hTameEval₀⟩ :=
    exists_firstLayerH1LinearEquiv p π s hs J F hF r hr hKer hTriv
  have hWildEval (c : H) (x : P) (g : Γ) (hg : (g : E) = x.val) :
      (e₀ c).1 (Additive.ofMul (r x)) = c (Additive.ofMul g) := hWildEval₀ c x g hg
  have hTameEval (c : H) (j : J) (g : Γ) (hg : (g : E) = s j.val) :
      (e₀ c).2 (Additive.ofMul j) = c (Additive.ofMul g) := hTameEval₀ c j g hg
  let lin : H ≃ₗ[ZMod p] ZMod p × Hd :=
    (e₀.trans (LinearEquiv.prodCongr (LinearEquiv.refl (ZMod p) Hd) eJ)).trans
      (LinearEquiv.prodComm (ZMod p) Hd (ZMod p))
  have hP (x : P) : (x : E) ∈ Γ := by
    change π x ∈ J
    rw [show π x = 1 from MonoidHom.mem_ker.mp x.property]
    exact J.one_mem
  let iP (x : P) : Γ := ⟨x.val, hP x⟩
  have hsJ (j : J) : s j.val ∈ Γ := by
    change π (s j.val) ∈ J
    rw [show π (s j.val) = j.val from DFunLike.congr_fun hs j.val]
    exact j.property
  let iJ (j : J) : Γ := ⟨s j.val, hsJ j⟩
  have hEval (t : T) (c : H) (x : Γ) :
      (ρH (κ t) c) (Additive.ofMul x) = c (Additive.ofMul (MulAut.conjNormal (s t⁻¹) x)) :=
    sectionConjugationH1_apply p π s hs J t c x
  have hLin (δ : T ⧸ J) (c : H) : lin (ρH δ c) = ρ₀ δ (lin c) := by
    obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective J δ
    apply Prod.ext
    · change eJ (e₀ (ρH (κ t) c)).2 = eJ (e₀ c).2
      apply congrArg eJ
      apply ContinuousAddMonoidHom.ext
      intro y
      let j := y.toMul
      change (e₀ (ρH (κ t) c)).2 (Additive.ofMul j) = (e₀ c).2 (Additive.ofMul j)
      rw [hTameEval _ j (iJ j) rfl, hEval]
      let j' := MulAut.conjNormal t⁻¹ j
      have heq : ((MulAut.conjNormal (s t⁻¹) (iJ j) : Γ) : E) = s j'.val := by
        change s t⁻¹ * s j.val * (s t⁻¹)⁻¹ = s (t⁻¹ * j.val * (t⁻¹)⁻¹)
        simp only [map_mul, map_inv]
      exact (hTameEval c j' _ heq).symm.trans (hJinv t⁻¹ j (e₀ c).2)
    · apply LinearMap.ext
      intro w
      obtain ⟨x, hx⟩ := hr w.toMul
      have hw : Additive.ofMul (r x) = w := congrArg Additive.ofMul hx
      rw [← hw]
      change (e₀ (ρH (κ t) c)).1 (Additive.ofMul (r x)) =
        (e₀ c).1 (ρ (κ t)⁻¹ (Additive.ofMul (r x)))
      rw [hWildEval _ x (iP x) rfl, hEval, ← map_inv κ, hρ]
      exact (hWildEval c _ _ rfl).symm
  let eH : ρH.Equiv ρ₀ := Representation.Equiv.mk lin fun δ => LinearMap.ext (hLin δ)
  refine ⟨eH, fun c => ?_⟩
  change (e₀ c).1 = 0 ↔ ∀ g : Γ, π (g : E) ∈ I₀ → c (Additive.ofMul g) = 0
  constructor
  · intro hc₀ g hg
    let j : J := ⟨π g.val, g.property⟩
    let x : P := ⟨g.val * (s j.val)⁻¹, MonoidHom.mem_ker.mpr (by
      change π (g.val * (s j.val)⁻¹) = 1
      rw [map_mul, map_inv, show π (s j.val) = π g.val from DFunLike.congr_fun hs j.val,
        mul_inv_cancel])⟩
    have he : iP x * iJ j = g := Subtype.ext (inv_mul_cancel_right g.val (s j.val))
    have hCx : c (Additive.ofMul (iP x)) = 0 := by
      rw [← hWildEval c x (iP x) rfl, hc₀]
      exact LinearMap.zero_apply _
    have hjI : j.val ∈ I₀ := hg
    have hCj : c (Additive.ofMul (iJ j)) = 0 :=
      (hTameEval c j (iJ j) rfl).symm.trans (hJinertia j hjI (e₀ c).2)
    rw [← he]
    change c (Additive.ofMul (iP x) + Additive.ofMul (iJ j)) = 0
    rw [map_add, hCx, hCj, add_zero]
  · intro hg
    apply LinearMap.ext
    intro w
    obtain ⟨x, hx⟩ := hr w.toMul
    have hw : Additive.ofMul (r x) = w := congrArg Additive.ofMul hx
    have hxI : π (iP x : E) ∈ I₀ := by
      change π x.val ∈ I₀
      rw [show π x.val = 1 from MonoidHom.mem_ker.mp x.property]
      exact I₀.one_mem
    rw [← hw, hWildEval c x (iP x) rfl, hg (iP x) hxI]
    exact (LinearMap.zero_apply _).symm

end JannsenWingberg
