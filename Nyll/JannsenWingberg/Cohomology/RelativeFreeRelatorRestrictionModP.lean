/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.RelativeFreeRelatorRestriction

/-! # Restriction to the cofinal relator orbit with mod-p coefficients -/

@[expose] public section

namespace JannsenWingberg.Model

private theorem map_characterOperator {R : Type*} {S : Type*} {Δ : Type*}
    [CommRing R] [CommRing S] [Group Δ] (N : Subgroup Δ) [Fintype N]
    (f : R →+* S) (k : R) (χ : Δ →* Rˣ) (σ : Δ) (a : Δ → R) (t : Δ) :
    f (modelCharacterOperator N k χ σ a t) =
      modelCharacterOperator N (f k) ((Units.map f.toMonoidHom).comp χ) σ (f ∘ a) t := by
  change f ((χ σ : R) * weightedCharacterAverage N k χ a t - a (t * σ)) =
      f (χ σ : R) * weightedCharacterAverage N (f k) ((Units.map f.toMonoidHom).comp χ)
        (f ∘ a) t - f (a (t * σ))
  rw [map_sub, map_mul, weightedCharacterAverage_apply, weightedCharacterAverage_apply,
    map_mul, map_sum]
  simp only [map_mul]
  rfl

/-- Transporting reduction modulo `p ^ 1` to `ZMod p` gives the residue map. -/
theorem padic_toZModPow_one_congr (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    ZMod.ringEquivCongr (pow_one p) (PadicInt.toZModPow 1 x) = PadicInt.toZMod x := by
  let m := (PadicInt.toZMod x).val
  have hm : PadicInt.toZMod (x - (m : ℤ_[p])) = 0 := by
    rw [map_sub, map_natCast]
    change PadicInt.toZMod x - ((PadicInt.toZMod x).val : ZMod p) = 0
    rw [ZMod.natCast_zmod_val, sub_self]
  have hk : RingHom.ker (PadicInt.toZModPow (p := p) 1) =
      RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [PadicInt.ker_toZModPow, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, pow_one]
  have hp : PadicInt.toZModPow 1 (x - (m : ℤ_[p])) = 0 := by
    rw [← RingHom.mem_ker, hk, RingHom.mem_ker]
    exact hm
  rw [map_sub, map_natCast, sub_eq_zero] at hp
  rw [hp, map_natCast]
  exact ZMod.natCast_zmod_val _

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable {Δ : Type*} [Group Δ] [Finite Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]

/-- With literal `ZMod p` coefficients, every profile in the image of the model operator is
realized by a character on the actual relative free preimage. -/
theorem exists_cofinal_relator_restriction_modP
    (κ : TamePresentation.Carrier p →ₜ* Δ)
    [Fintype (Subgroup.zpowers (κ (TamePresentation.tau p)))]
    (χ : Δ →* ℤ_[p]ˣ) (hχσ : χ (κ (TamePresentation.sigma p)) = 1)
    (hχτ : χ (κ (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1)
    (k : ZMod p) (hk : k * (orderOf (κ (TamePresentation.tau p)) : ZMod p) = 1)
    (a : Δ → ZMod p) :
    let U := (κ.comp ((tameProjection p h).comp (fromRelativeFree p h))).toMonoidHom.ker
    let χR := (Units.map (PadicInt.toZMod (p := p)).toMonoidHom).comp χ
    ∃ (c : U →ₜ* Multiplicative (ZMod p)) (r : U),
      r.val = ProPResidual.mk p wild {freeTameRelator p} (freeWildRelator p h) ∧
      ∀ t : TamePresentation.Carrier p,
        (c (MulAut.conjNormal (relativeTameSection p t) r)).toAdd =
          modelCharacterOperator (Subgroup.zpowers (κ (TamePresentation.tau p)))
            k χR (κ (TamePresentation.sigma p)) a (κ t) := by
  intro U χR
  let e := ZMod.ringEquivCongr (pow_one p)
  let eMul : Multiplicative (ZMod (p ^ 1)) →ₜ* Multiplicative (ZMod p) :=
    ⟨(AddEquiv.toMultiplicative e.toAddEquiv).toMonoidHom, continuous_of_discreteTopology⟩
  let k₀ := e.symm k
  let a₀ := e.symm ∘ a
  have hk₀ : k₀ * (orderOf (κ (TamePresentation.tau p)) : ZMod (p ^ 1)) = 1 := by
    apply e.injective
    rw [map_mul, show e k₀ = k from e.apply_symm_apply k, map_natCast, hk, map_one]
  obtain ⟨c, r, hr, hc⟩ :=
    exists_cofinal_relator_restriction p 1 h κ χ hχσ hχτ hh k₀ hk₀ a₀
  let χ₀ := (Units.map (PadicInt.toZModPow 1 (p := p)).toMonoidHom).comp χ
  have hχ : (Units.map e.toRingHom.toMonoidHom).comp χ₀ = χR := by
    apply MonoidHom.ext
    intro t
    apply Units.ext
    exact padic_toZModPow_one_congr p (χ t)
  have ha : ⇑e.toRingHom ∘ a₀ = a := funext fun t => e.apply_symm_apply (a t)
  refine ⟨eMul.comp c, r, hr, fun t => ?_⟩
  change e (c (MulAut.conjNormal (relativeTameSection p t) r)).toAdd =
    modelCharacterOperator (Subgroup.zpowers (κ (TamePresentation.tau p)))
      k χR (κ (TamePresentation.sigma p)) a (κ t)
  rw [hc t]
  change e.toRingHom (modelCharacterOperator _ k₀ χ₀ _ a₀ (κ t)) = _
  rw [map_characterOperator, hχ, ha]
  exact congrArg (fun z => modelCharacterOperator (Subgroup.zpowers (κ (TamePresentation.tau p)))
    z χR (κ (TamePresentation.sigma p)) a (κ t)) (e.apply_symm_apply k)

end JannsenWingberg.Model

namespace JannsenWingberg.FiniteExtensionModel

/-- Reduction of the full relative-free restriction formula to literal mod-`p`
coefficients keeps the original model depth and the specified tame quotient. -/
theorem exists_cofinal_relator_restriction_modP
    (p : ℕ) [Fact p.Prime] (hp : 2 < p) (f n depth : ℕ) (hf : 0 < f)
    (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
    {Δ : Type*} [Group Δ] [Finite Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]
    (κ : TamePresentation.Carrier (p ^ f) →ₜ* Δ)
    [Fintype (Subgroup.zpowers (κ (TamePresentation.tau (p ^ f))))]
    (χ : Δ →* (ZMod p)ˣ)
    (hχσ : (χ (κ (TamePresentation.sigma (p ^ f))) : ZMod p) = PadicInt.toZMod (g : ℤ_[p]))
    (hχτ : χ (κ (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZMod (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
      (↑((χ (κ (TamePresentation.tau (p ^ f))))⁻¹) : ZMod p) ^ j)
    (invOrder : ZMod p)
    (hOrder : invOrder * (orderOf (κ (TamePresentation.tau (p ^ f))) : ZMod p) = 1)
    (v : Δ → ZMod p) :
    let q := fromRelativeFree p f n depth g β a b
    let π := tameProjection p f n depth g β a b hf
    let U := (κ.comp (π.comp q)).toMonoidHom.ker
    ∃ (c : U →ₜ* Multiplicative (ZMod p)) (r : U),
      r.val = relativeWildRelator p f n depth g β a b ∧
      ∀ t : TamePresentation.Carrier (p ^ f),
        (c (MulAut.conjNormal (relativeTameSection p f n t) r)).toAdd =
          modelCharacterOperator (Subgroup.zpowers (κ (TamePresentation.tau (p ^ f))))
            invOrder χ (κ (TamePresentation.sigma (p ^ f))) v (κ t) := by
  intro q π U
  let e := ZMod.ringEquivCongr (pow_one p)
  let eMul : Multiplicative (ZMod (p ^ 1)) →ₜ* Multiplicative (ZMod p) :=
    ⟨(AddEquiv.toMultiplicative e.toAddEquiv).toMonoidHom, continuous_of_discreteTopology⟩
  let χ₀ := (Units.map e.symm.toMonoidHom).comp χ
  let k₀ := e.symm invOrder
  let v₀ := e.symm ∘ v
  have hσ₀ : (χ₀ (κ (TamePresentation.sigma (p ^ f))) : ZMod (p ^ 1)) =
      PadicInt.toZModPow 1 (g : ℤ_[p]) := by
    apply e.injective
    change e (e.symm (χ (κ (TamePresentation.sigma (p ^ f))) : ZMod p)) = _
    rw [e.apply_symm_apply, Model.padic_toZModPow_one_congr]
    exact hχσ
  have hτ₀ : χ₀ (κ (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1 := by
    change Units.map e.symm.toMonoidHom (χ (κ (TamePresentation.tau (p ^ f)))) ^
      (p - 1) = 1
    rw [← map_pow, hχτ, map_one]
  have hβ₀ (j : ℕ) : PadicInt.toZModPow 1
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ₀ (κ (TamePresentation.tau (p ^ f))))⁻¹) : ZMod (p ^ 1)) ^ j := by
    apply e.injective
    rw [Model.padic_toZModPow_one_congr, map_pow]
    change PadicInt.toZMod (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
      e (e.symm (↑((χ (κ (TamePresentation.tau (p ^ f))))⁻¹) : ZMod p)) ^ j
    rw [e.apply_symm_apply]
    exact hβ j
  have hk₀ : k₀ * (orderOf (κ (TamePresentation.tau (p ^ f))) : ZMod (p ^ 1)) = 1 := by
    apply e.injective
    rw [map_mul, show e k₀ = invOrder from e.apply_symm_apply invOrder,
      map_natCast, hOrder, map_one]
  obtain ⟨c, r, hr, hc⟩ := exists_cofinal_relator_restriction p hp f n depth 1 hf
    g β a b κ χ₀ hσ₀ hτ₀ hβ₀ k₀ hk₀ v₀
  have hχ : (Units.map e.toRingHom.toMonoidHom).comp χ₀ = χ := by
    apply MonoidHom.ext
    intro t
    apply Units.ext
    exact e.apply_symm_apply (χ t : ZMod p)
  have hv : ⇑e.toRingHom ∘ v₀ = v := funext fun t => e.apply_symm_apply (v t)
  refine ⟨eMul.comp c, r, hr, fun t => ?_⟩
  change e (c (MulAut.conjNormal (relativeTameSection p f n t) r)).toAdd =
    modelCharacterOperator (Subgroup.zpowers (κ (TamePresentation.tau (p ^ f))))
      invOrder χ (κ (TamePresentation.sigma (p ^ f))) v (κ t)
  rw [hc t]
  change e.toRingHom (modelCharacterOperator _ k₀ χ₀ _ v₀ (κ t)) = _
  rw [Model.map_characterOperator, hχ, hv]
  exact congrArg (fun z =>
    modelCharacterOperator (Subgroup.zpowers (κ (TamePresentation.tau (p ^ f))))
      z χ (κ (TamePresentation.sigma (p ^ f))) v (κ t)) (e.apply_symm_apply invOrder)

end JannsenWingberg.FiniteExtensionModel
