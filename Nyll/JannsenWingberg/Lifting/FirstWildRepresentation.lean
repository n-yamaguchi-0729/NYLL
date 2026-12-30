/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.FirstWildHom
public import Nyll.ProCGroups.ProP.FrattiniQuotient
public import Mathlib.RepresentationTheory.Basic
import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.CoprimeValueTerm

/-! # The descended conjugation representation on the first wild image -/

public section

open scoped IsMulCommutative
open ClassFieldTower.ProP ProCGroups.ProC Representation
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_eq_one_iff)

namespace JannsenWingberg

universe u v

variable {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {T : Type v} [Group T] [TopologicalSpace T]

/-- Conjugation by the chosen section gives a representation of the finite tame
level on the original wild image in the first quotient of the ambient group. -/
theorem exists_firstWildRepresentation (p : ℕ) [Fact p.Prime]
    (π : E →ₜ* T) (s : T →ₜ* E) (hs : π.comp s = ContinuousMonoidHom.id T)
    (J : Subgroup T) [J.Normal] (F : OpenNormalSubgroup E)
    (hF : (F : Subgroup E) =
      (closedPowerCommutator p (J.comap π.toMonoidHom)).map
        (J.comap π.toMonoidHom).subtype) :
    let q := (quotientProj F).toMonoidHom.domRestrict π.toMonoidHom.ker
    let W := q.range
    let r := q.rangeRestrict
    ∃ hc : IsMulCommutative W,
      letI : IsMulCommutative W := hc
      ∃ hp : ∀ x : W, x ^ p = 1,
        letI : Module (ZMod p) (Additive W) := AddCommGroup.zmodModule (fun x => hp x.toMul)
        ∃ ρ : Representation (ZMod p) (T ⧸ J) (Additive W),
          ∀ t x, (ρ (QuotientGroup.mk' J t)).toFun (Additive.ofMul (r x)) =
            Additive.ofMul (r (MulAut.conjNormal (s t) x)) := by
  intro q W r
  let Γ := J.comap π.toMonoidHom
  let P := π.toMonoidHom.ker
  let f := quotientProj F
  let g := f.toMonoidHom.comp Γ.subtype
  have hkill : closedPowerCommutator p Γ ≤ g.ker := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    change quotientProj F (x : E) = 1
    apply quotientProj_eq_one_iff.mpr
    rw [hF]
    exact ⟨x, hx, rfl⟩
  let : (closedPowerCommutator p Γ).Normal := closedPowerCommutator_normal p Γ
  let Γ₁ := powerCommutatorQuotient p Γ
  let : IsMulCommutative Γ₁ := powerCommutatorQuotient_isMulCommutative p Γ
  let l : Γ₁ →* E ⧸ (F : Subgroup E) := QuotientGroup.lift _ g hkill
  have hl (x : Γ) : l (powerCommutatorQuotientMk p Γ x) = f (x : E) := rfl
  have hComm (x y : Γ) : Commute (f (x : E)) (f (y : E)) := by
    rw [← hl x, ← hl y]
    exact (show Commute (powerCommutatorQuotientMk p Γ x)
      (powerCommutatorQuotientMk p Γ y) from mul_comm' _ _).map l
  have hPow (x : Γ) : f (x : E) ^ p = 1 := by
    rw [← hl x, ← map_pow, powerCommutatorQuotient_pow_eq_one p Γ, map_one]
  have hP : P ≤ Γ := by
    intro x hx
    change π x ∈ J
    rw [show π x = 1 from MonoidHom.mem_ker.mp hx]
    exact J.one_mem
  let i : P →* Γ := Subgroup.inclusion hP
  have hr : Function.Surjective r := q.rangeRestrict_surjective
  let hc : IsMulCommutative W := by
    constructor
    constructor
    intro x y
    obtain ⟨x, rfl⟩ := hr x
    obtain ⟨y, rfl⟩ := hr y
    exact Subtype.ext (hComm (i x) (i y)).eq
  let : IsMulCommutative W := hc
  have hp (x : W) : x ^ p = 1 := by
    obtain ⟨x, rfl⟩ := hr x
    exact Subtype.ext (hPow (i x))
  let : Module (ZMod p) (Additive W) := AddCommGroup.zmodModule (fun x => hp x.toMul)
  have hW : W = P.map f.toMonoidHom := by
    change (f.toMonoidHom.comp P.subtype).range = P.map f.toMonoidHom
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  let : W.Normal := by
    rw [hW]
    exact Subgroup.Normal.map inferInstance f.toMonoidHom
      (QuotientGroup.mk'_surjective (F : Subgroup E))
  let a : T →* MulAut W := MulAut.conjNormal.comp (f.toMonoidHom.comp s.toMonoidHom)
  have ha (t : T) (ht : t ∈ J) : a t = 1 := by
    apply MulEquiv.ext
    intro x
    obtain ⟨x, rfl⟩ := hr x
    have hst : s t ∈ Γ := by
      change π (s t) ∈ J
      rw [show π (s t) = t from DFunLike.congr_fun hs t]
      exact ht
    apply Subtype.ext
    change f (s t) * f (x : E) * (f (s t))⁻¹ = f (x : E)
    have hcomm : f (s t) * f (x : E) = f (x : E) * f (s t) :=
      (hComm ⟨s t, hst⟩ (i x)).eq
    rw [hcomm, mul_assoc, mul_inv_cancel, mul_one]
  let aJ := QuotientGroup.lift J a ha
  let : MulDistribMulAction (T ⧸ J) W := MulDistribMulAction.compHom W aJ
  let ρ₀ := Representation.ofMulDistribMulAction (T ⧸ J) W
  let ρ := Representation.overZMod p ρ₀
  refine ⟨hc, hp, ρ, fun t x => ?_⟩
  apply Additive.toMul.injective
  apply Subtype.ext
  change f (s t) * f (x : E) * (f (s t))⁻¹ = f (s t * (x : E) * (s t)⁻¹)
  rw [map_mul, map_mul, map_inv]

end JannsenWingberg
