/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
import StacksFrontier.RingTheory.DiscreteValuationRing.Unramified

/-! # A rational place from the image of a local ring -/

public section

namespace AlgebraicCurve

open IsLocalRing

/-- Work on the image itself. The first isomorphism theorem supplies
Noetherianity, and the Stacks DVR criterion gives the uniformizer there. -/
private theorem image_parameter {A L : Type*} [CommRing A] [IsLocalRing A] [Field L]
    (ρ : A →+* L) (t : A) (q : Ideal A) (ker : RingHom.ker ρ = q)
    (proper : q ≠ maximalIdeal A) (gen : maximalIdeal A = Ideal.span {t} ⊔ q)
    (noeth : IsNoetherianRing (A ⧸ q)) :
    IsDiscreteValuationRing ρ.range ∧ Irreducible (ρ.rangeRestrict t) := by
  subst q
  let f := ρ.rangeRestrict
  have onto : Function.Surjective f := ρ.rangeRestrict_surjective
  have : IsLocalRing ρ.range := IsLocalRing.of_surjective' f onto
  have : IsLocalHom f := IsLocalHom.of_surjective f onto
  let e := RingHom.quotientKerEquivRange ρ
  have : IsNoetherianRing ρ.range :=
    isNoetherianRing_of_surjective _ _ e.toRingHom e.surjective
  have nz : f t ≠ 0 := by
    intro h
    have ht : t ∈ RingHom.ker ρ := RingHom.mem_ker.mpr (congrArg Subtype.val h)
    exact proper (gen.trans (sup_eq_right.mpr ((Ideal.span_singleton_le_iff_mem _).mpr ht))).symm
  have killed : (RingHom.ker ρ).map f = ⊥ := by
    refine (Ideal.map_eq_bot_iff_le_ker f).mpr fun a ha => ?_
    exact RingHom.mem_ker.mpr (Subtype.ext (RingHom.mem_ker.mp ha))
  have span : maximalIdeal ρ.range = Ideal.span {f t} := by
    rw [← map_maximalIdeal_of_surjective f onto, gen, Ideal.map_sup, killed,
      sup_bot_eq, Ideal.map_span, Set.image_singleton]
  obtain ⟨_, dvr, irr⟩ :=
    isDiscreteValuationRing_of_maximalIdeal_eq_span span (IsSMulRegular.of_ne_zero nz)
  exact ⟨dvr, irr⟩

theorem exists_place_residue_eq_algebraMap_of_maximalIdeal_eq_span_sup
    {k : Type} [Field k] {Fbar : Type} [Field Fbar] [Algebra k Fbar]
    {F : Type} [Field F]
    (B : ValuationSubring F) (res : ↥B →+* Fbar) (hres : Function.Surjective res)
    (hker : RingHom.ker res = maximalIdeal ↥B)
    (S : Subring F) (hSB : ∀ f : ↥S, (f : F) ∈ B) (hS : IsLocalRing ↥S)
    (χ₀ : ↥S →+* k) (hχ₀ : RingHom.ker χ₀ = maximalIdeal ↥S)
    (hconst : ∀ c : k, ∃ a : ↥S, χ₀ a = c ∧ res ⟨(a : F), hSB a⟩ = algebraMap k Fbar c)
    (𝔮 : Ideal ↥S) (h𝔮 : ∀ f : ↥S, f ∈ 𝔮 ↔ (⟨(f : F), hSB f⟩ : ↥B) ∈ maximalIdeal ↥B)
    (t : ↥S) (hmax : maximalIdeal ↥S = Ideal.span {t} ⊔ 𝔮) (hne : 𝔮 ≠ maximalIdeal ↥S)
    (hnoeth : IsNoetherianRing (↥S ⧸ 𝔮))
    (hfrac : ∀ b : ↥B, ∃ g h : ↥S, h ∉ 𝔮 ∧ (b : F) * (h : F) = (g : F)) :
    ∃ Q : Place k Fbar, Q.IsRational ∧
      (∀ Q' : Place k Fbar, (∀ f : ↥S, res ⟨(f : F), hSB f⟩ ∈ Q'.toValuationSubring) → Q' = Q) ∧
      (∀ f : ↥S, ∃ hm : res ⟨(f : F), hSB f⟩ ∈ Q.toValuationSubring,
        IsLocalRing.residue ↥Q.toValuationSubring ⟨res ⟨(f : F), hSB f⟩, hm⟩ =
          algebraMap k Q.ResidueField (χ₀ f)) ∧
      Q.ord (res ⟨(t : F), hSB t⟩) = 1 := by
  let j := S.subtype.codRestrict B.toSubring hSB
  let ρ := res.comp j
  have ker : RingHom.ker ρ = 𝔮 := by
    apply Ideal.ext
    intro a
    rw [h𝔮, ← hker]
    exact Iff.rfl
  obtain ⟨dvr, irr⟩ := image_parameter ρ t 𝔮 ker hne hmax hnoeth
  let f := ρ.rangeRestrict
  have onto : Function.Surjective f := ρ.rangeRestrict_surjective
  have : IsLocalHom f := IsLocalHom.of_surjective f onto
  have : FaithfulSMul ρ.range Fbar :=
    (faithfulSMul_iff_algebraMap_injective ρ.range Fbar).mpr Subtype.val_injective
  have : IsFractionRing ρ.range Fbar := by
    apply IsFractionRing.of_field
    intro x
    obtain ⟨b, rfl⟩ := hres x
    obtain ⟨g, a, ha, e⟩ := hfrac b
    have nz : ρ a ≠ 0 := fun z => ha (ker ▸ RingHom.mem_ker.mpr z)
    refine ⟨f g, f a, (eq_div_iff nz).mpr ?_⟩
    exact (map_mul res b (j a)).symm.trans (congrArg res (show b * j a = j g from Subtype.ext e))
  let O : ValuationSubring Fbar := .ofSubring ρ.range fun x =>
    (ValuationRing.isInteger_or_isInteger ρ.range x).imp
      (fun ⟨a, e⟩ => e ▸ a.property) (fun ⟨a, e⟩ => e ▸ a.property)
  have proper : O ≠ ⊤ := by
    intro top
    have inv : (ρ t)⁻¹ ∈ O := top.symm ▸ ValuationSubring.mem_top _
    exact irr.not_isUnit (IsUnit.of_mul_eq_one ⟨(ρ t)⁻¹, inv⟩
      (Subtype.ext (mul_inv_cancel₀ (show ρ t ≠ 0 from fun z => irr.ne_zero (Subtype.ext z)))))
  have constants (c : k) : algebraMap k Fbar c ∈ O := by
    obtain ⟨a, _, eq⟩ := hconst c
    exact ⟨a, eq⟩
  let Q : Place k Fbar := ⟨O, constants, proper, inferInstanceAs (IsPrincipalIdealRing ρ.range)⟩
  let := Q.constants.toAlgebra
  have compat (a : S) : residue Q.toValuationSubring (f a) =
      algebraMap k Q.ResidueField (χ₀ a) := by
    obtain ⟨b, hb, lift⟩ := hconst (χ₀ a)
    have mem : a - b ∈ (maximalIdeal ρ.range).comap f := by
      rw [maximalIdeal_comap, ← hχ₀, RingHom.mem_ker, map_sub, hb, sub_self]
    have eq : residue Q.toValuationSubring (f (a - b)) = 0 :=
      (residue_eq_zero_iff _).mpr mem
    erw [map_sub, map_sub, sub_eq_zero] at eq
    rw [eq, IsScalarTower.algebraMap_apply k Q.toValuationSubring Q.ResidueField]
    have same : f b = (algebraMap k Q.toValuationSubring (χ₀ a) : Q.toValuationSubring) := by
      apply Subtype.ext
      rw [Place.coe_algebraMap]
      exact lift
    exact congrArg (residue Q.toValuationSubring) same
  refine ⟨Q, ?_, ?_, fun a => ⟨(f a).property, compat a⟩, Q.ord_coe_irreducible irr⟩
  · intro x
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
    obtain ⟨a, rfl⟩ := onto r
    exact ⟨χ₀ a, (compat a).symm⟩
  · intro P contains
    symm
    apply Place.eq_of_toValuationSubring_le
    rintro _ ⟨a, rfl⟩
    exact contains a

end AlgebraicCurve
