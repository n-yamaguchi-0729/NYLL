/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel
public import Nyll.JannsenWingberg.Lifting.TwoLayerPower

/-! # Twisted characters of two adjacent lower-central layers

The induction of §11 of `padic_AbsoluteGalois_Simplification.tex` uses the same
quotient marking at every stage. Scalar orientation gives the first step, and the
actual two-layer power map advances the induction.
-/

public section

namespace JannsenWingberg.LowerQCentral

open scoped commutatorElement

variable {G Γ A : Type*} [Group G] [Group Γ] [AddCommGroup A]

/-- A character of a two-layer quotient, pulled back to the original term. -/
abbrev characterOnTerm {Q j : ℕ} (f : Additive (TwoLayers (G := G) Q j) →+ A) :
    Additive (term (G := G) Q j) →+ A :=
  f.comp (QuotientGroup.mk' ((term (G := G) Q (j + 2)).subgroupOf (term Q j))).toAdditive

private theorem successor_killed_of_generators {Q j : ℕ} {H : Subgroup G}
    (hle : term Q (j + 1) ≤ H) (F : Additive H →+ A)
    (hpow : ∀ x (hx : x ∈ term (G := G) Q j),
      F (Additive.ofMul (⟨x ^ Q, hle (pow_mem_term_succ Q j hx)⟩ : H)) = 0)
    (hcomm : ∀ x (hx : x ∈ term (G := G) Q j) y,
      F (Additive.ofMul (⟨⁅x, y⁆, hle (commutator_mem_term_succ Q j hx y)⟩ : H)) = 0)
    (x : term (G := G) Q (j + 1)) : F (Additive.ofMul (Subgroup.inclusion hle x)) = 0 := by
  let K := F.toMultiplicativeRight.ker.map H.subtype
  have hK : term Q (j + 1) ≤ K := by
    rw [term_succ]
    apply sup_le
    · rw [relativePower_eq_closure, Subgroup.closure_le]
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨⟨a ^ Q, hle (pow_mem_term_succ Q j ha)⟩, hpow a ha, rfl⟩
    · apply Subgroup.commutator_le.mpr
      intro a ha b _
      exact ⟨⟨⁅a, b⁆, hle (commutator_mem_term_succ Q j ha b)⟩, hcomm a ha b, rfl⟩
  obtain ⟨y, hy, hyx⟩ := hK x.property
  have he : y = Subgroup.inclusion hle x := Subtype.ext hyx
  rw [← he]
  exact hy

private theorem relative_mk_eq {Q j : ℕ} {x y : term (G := G) Q j}
    (h : QuotientGroup.mk' (term Q (j + 2)) x.val = QuotientGroup.mk' (term Q (j + 2)) y.val) :
    QuotientGroup.mk' _ x = (QuotientGroup.mk' _ y : TwoLayers Q j) :=
  (QuotientGroup.eq_iff_div_mem (N := (term (G := G) Q (j + 2)).subgroupOf (term Q j))).mpr
    ((QuotientGroup.eq_iff_div_mem (N := term (G := G) Q (j + 2))).mp h)

private theorem characterOnTerm_comm {Q j : ℕ} {R : Type*} [Ring R] [Module R A]
    (f : Additive (TwoLayers (G := G) Q j) →+ A) (x : term (G := G) Q j)
    (c : G) (u : R)
    (he : characterOnTerm f (Additive.ofMul (MulAut.conjNormal c x)) =
      u • characterOnTerm f (Additive.ofMul x)) :
    characterOnTerm f (Additive.ofMul ((MulAut.conjNormal c x) * x⁻¹)) =
      (u - 1) • characterOnTerm f (Additive.ofMul x) := by
  rw [ofMul_mul, ofMul_inv, map_add, map_neg, he, sub_smul, one_smul,
    sub_eq_add_neg]

private theorem smul_eq_zero_of_multiple {Q : ℕ} [Module (ZMod (Q ^ 2)) A]
    {u : ZMod (Q ^ 2)} (hu : ∃ k : ZMod (Q ^ 2), u = k * (Q : ZMod (Q ^ 2)))
    {a : A} (ha : Q • a = 0) : u • a = 0 := by
  obtain ⟨k, rfl⟩ := hu
  rw [mul_smul, Nat.cast_smul_eq_nsmul, ha, smul_zero]

private theorem negQ_smul_of_orientation {Q : ℕ} [Module (ZMod (Q ^ 2)) A]
    {u : ZMod (Q ^ 2)} (hu : u = 1 - Q) (a : A) : (u - 1) • a = -(Q • a) := by
  have h : (1 : ZMod (Q ^ 2)) - (Q : ZMod (Q ^ 2)) - 1 = -(Q : ZMod (Q ^ 2)) := by abel
  rw [hu, h, neg_smul, Nat.cast_smul_eq_nsmul]

private theorem term_one_nsmul_character_eq_zero {Q : ℕ} (hQ : Odd Q)
    [Module (ZMod (Q ^ 2)) A]
    (ψ : Γ →* G ⧸ term (G := G) Q 1) (hψ : Function.Surjective ψ)
    (θ : Γ →* (ZMod (Q ^ 2))ˣ)
    (hθ : ∀ g, ∃ k : ZMod (Q ^ 2), (θ g : ZMod (Q ^ 2)) - 1 = k * (Q : ZMod (Q ^ 2)))
    (hneg : ∃ g, (θ g : ZMod (Q ^ 2)) = 1 - Q)
    (f : Additive (TwoLayers (G := G) Q 1) →+ A)
    (hf : ∀ g c, ψ g = QuotientGroup.mk' (term Q 1) c → ∀ x : term (G := G) Q 1,
      characterOnTerm f (Additive.ofMul (MulAut.conjNormal c x)) =
        (θ g : ZMod (Q ^ 2)) • characterOnTerm f (Additive.ofMul x))
    (x : term (G := G) Q 1) : Q • characterOnTerm f (Additive.ofMul x) = 0 := by
  let F := characterOnTerm f
  have htop (a : G) : a ∈ term Q 0 := by
    rw [term_zero]
    exact Subgroup.mem_top a
  let power (a : G) : term (G := G) Q 1 := ⟨a ^ Q, pow_mem_term_succ Q 0 (htop a)⟩
  let comm (a b : G) : term (G := G) Q 1 := ⟨⁅a, b⁆, commutator_mem_term_succ Q 0 (htop a) b⟩
  let valuePower (a : G) := F (Additive.ofMul (power a))
  let valueComm (a b : G) := F (Additive.ofMul (comm a b))
  let π := QuotientGroup.mk' (term (G := G) Q 3)
  have hcommPowRight (a b : G) : valueComm a (b ^ Q) = Q • valueComm a b := by
    have h : π (comm a (b ^ Q)).val = π ((comm a b) ^ Q).val :=
      (commutator_pow_right_mod_four hQ a b).trans (map_pow π ⁅a, b⁆ Q).symm
    have h₁ := congrArg (fun y : TwoLayers (G := G) Q 1 => f (Additive.ofMul y))
      (relative_mk_eq h)
    change valueComm a (b ^ Q) = F (Additive.ofMul ((comm a b) ^ Q)) at h₁
    rw [ofMul_pow, map_nsmul] at h₁
    exact h₁
  have hcommPowLeft (a b : G) : valueComm (a ^ Q) b = Q • valueComm a b := by
    have h : π (comm (a ^ Q) b).val = π ((comm a b) ^ Q).val :=
      (commutator_pow_left_mod_four hQ a b).trans (map_pow π ⁅a, b⁆ Q).symm
    have h₁ := congrArg (fun y : TwoLayers (G := G) Q 1 => f (Additive.ofMul y))
      (relative_mk_eq h)
    change valueComm (a ^ Q) b = F (Additive.ofMul ((comm a b) ^ Q)) at h₁
    rw [ofMul_pow, map_nsmul] at h₁
    exact h₁
  have hswap (a b : G) : valueComm a b = -valueComm b a := by
    have he : comm a b = (comm b a)⁻¹ := Subtype.ext (commutatorElement_inv b a).symm
    change F (Additive.ofMul (comm a b)) = -F (Additive.ofMul (comm b a))
    rw [he, ofMul_inv, map_neg]
  have horient (g : Γ) (c : G) (hg : ψ g = QuotientGroup.mk' (term Q 1) c) (a : G) :
      valueComm c (a ^ Q) = ((θ g : ZMod (Q ^ 2)) - 1) • valuePower a := by
    have he : comm c (a ^ Q) = (MulAut.conjNormal c (power a)) * (power a)⁻¹ :=
      Subtype.ext rfl
    change F (Additive.ofMul (comm c (a ^ Q))) = _
    rw [he]
    exact characterOnTerm_comm f (power a) c (θ g : ZMod (Q ^ 2)) (hf g c hg (power a))
  obtain ⟨g₀, hg₀⟩ := hneg
  obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective (term (G := G) Q 1) (ψ g₀)
  have hvanish (b : G) : valueComm a (b ^ Q) = -(Q • valuePower b) :=
    (horient g₀ a ha.symm b).trans (negQ_smul_of_orientation hg₀ (valuePower b))
  have hself : valueComm a (a ^ Q) = 0 := by
    have he : comm a (a ^ Q) = 1 := Subtype.ext ((Commute.refl a).pow_right Q).commutator_eq
    change F (Additive.ofMul (comm a (a ^ Q))) = 0
    rw [he, ofMul_one, map_zero]
  have ha₀ : Q • valuePower a = 0 := neg_eq_zero.mp ((hvanish a).symm.trans hself)
  have hpow (b : G) : Q • valuePower b = 0 := by
    obtain ⟨g, hg⟩ := hψ (QuotientGroup.mk' (term (G := G) Q 1) b)
    have hv : valueComm b (a ^ Q) = 0 :=
      (horient g b hg a).trans (smul_eq_zero_of_multiple (hθ g) ha₀)
    have hh := hvanish b
    rw [hswap a (b ^ Q), hcommPowLeft b a, ← hcommPowRight b a, hv, neg_zero] at hh
    exact neg_eq_zero.mp hh.symm
  have hcomm (b c : G) : Q • valueComm b c = 0 := by
    obtain ⟨g, hg⟩ := hψ (QuotientGroup.mk' (term (G := G) Q 1) c)
    have hv : valueComm c (b ^ Q) = 0 :=
      (horient g c hg b).trans (smul_eq_zero_of_multiple (hθ g) (hpow b))
    rw [← hcommPowLeft b c, hswap (b ^ Q) c, hv, neg_zero]
  exact successor_killed_of_generators (Q := Q) (j := 0) (le_refl (term (G := G) Q 1))
    (Q • F) (fun a _ => hpow a) (fun a _ b => hcomm a b) x

private theorem kills_successor_of_nsmul_eq_zero {Q j : ℕ} [Module (ZMod (Q ^ 2)) A]
    (ψ : Γ →* G ⧸ term (G := G) Q 1) (hψ : Function.Surjective ψ)
    (θ : Γ →* (ZMod (Q ^ 2))ˣ)
    (hθ : ∀ g, ∃ k : ZMod (Q ^ 2), (θ g : ZMod (Q ^ 2)) - 1 = k * (Q : ZMod (Q ^ 2)))
    (f : Additive (TwoLayers (G := G) Q j) →+ A)
    (hf : ∀ g c, ψ g = QuotientGroup.mk' (term Q 1) c → ∀ x : term (G := G) Q j,
      characterOnTerm f (Additive.ofMul (MulAut.conjNormal c x)) =
        (θ g : ZMod (Q ^ 2)) • characterOnTerm f (Additive.ofMul x))
    (hzero : ∀ x : term (G := G) Q j, Q • characterOnTerm f (Additive.ofMul x) = 0)
    (x : term (G := G) Q (j + 1)) :
    characterOnTerm f (Additive.ofMul (Subgroup.inclusion (term_succ_le Q j) x)) = 0 := by
  let F := characterOnTerm f
  apply successor_killed_of_generators (term_succ_le Q j) F _ _ x
  · intro a ha
    change F (Additive.ofMul ((⟨a, ha⟩ : term (G := G) Q j) ^ Q)) = 0
    rw [ofMul_pow, map_nsmul]
    exact hzero ⟨a, ha⟩
  · intro a ha c
    obtain ⟨g, hg⟩ := hψ (QuotientGroup.mk' (term (G := G) Q 1) c)
    let y : term (G := G) Q j := ⟨a, ha⟩
    have hc : ⁅a, c⁆ ∈ term Q j := term_succ_le Q j (commutator_mem_term_succ Q j ha c)
    have he : (⟨⁅a, c⁆, hc⟩ : term (G := G) Q j) = ((MulAut.conjNormal c y) * y⁻¹)⁻¹ :=
      Subtype.ext (commutatorElement_inv c a).symm
    rw [he, ofMul_inv, map_neg]
    have hh := characterOnTerm_comm f y c (θ g : ZMod (Q ^ 2)) (hf g c hg y)
    change F (Additive.ofMul (MulAut.conjNormal c y * y⁻¹)) = _ at hh
    rw [hh, smul_eq_zero_of_multiple (hθ g) (hzero y), neg_zero]

/-- A twisted character for the scalar orientation kills the successor layer. The same
quotient marking is used at every stage of the induction. -/
theorem twistedCharacter_kills_next_layer {Q j : ℕ} (hQ : Odd Q) (hj : 1 ≤ j)
    [Module (ZMod (Q ^ 2)) A]
    (ψ : Γ →* G ⧸ term (G := G) Q 1) (hψ : Function.Surjective ψ)
    (θ : Γ →* (ZMod (Q ^ 2))ˣ)
    (hθ : ∀ g, ∃ k : ZMod (Q ^ 2), (θ g : ZMod (Q ^ 2)) - 1 = k * (Q : ZMod (Q ^ 2)))
    (hneg : ∃ g, (θ g : ZMod (Q ^ 2)) = 1 - Q)
    (f : Additive (TwoLayers (G := G) Q j) →+ A)
    (hf : ∀ g c, ψ g = QuotientGroup.mk' (term Q 1) c → ∀ x : term (G := G) Q j,
      characterOnTerm f (Additive.ofMul (MulAut.conjNormal c x)) =
        (θ g : ZMod (Q ^ 2)) • characterOnTerm f (Additive.ofMul x))
    (x : term (G := G) Q (j + 1)) :
    characterOnTerm f (Additive.ofMul (Subgroup.inclusion (term_succ_le Q j) x)) = 0 := by
  induction j, hj using Nat.le_induction with
  | base =>
    exact kills_successor_of_nsmul_eq_zero ψ hψ θ hθ f hf
      (term_one_nsmul_character_eq_zero hQ ψ hψ θ hθ hneg f hf) x
  | succ j hj ih =>
    let P := twoLayerPower (G := G) hQ hj
    let prev := f.comp P.toAdditive
    have hprev (g : Γ) (c : G) (hg : ψ g = QuotientGroup.mk' (term Q 1) c)
        (y : term (G := G) Q j) :
        characterOnTerm prev (Additive.ofMul (MulAut.conjNormal c y)) =
          (θ g : ZMod (Q ^ 2)) • characterOnTerm prev (Additive.ofMul y) := by
      change f (Additive.ofMul (P (QuotientGroup.mk' _ (MulAut.conjNormal c y)))) =
        (θ g : ZMod (Q ^ 2)) • f (Additive.ofMul (P (QuotientGroup.mk' _ y)))
      rw [twoLayerPower_conj_mk, twoLayerPower_mk]
      exact hf g c hg ⟨y.val ^ Q, pow_mem_term_succ Q j y.property⟩
    have hzero (y : term (G := G) Q (j + 1)) : Q • characterOnTerm f (Additive.ofMul y) = 0 := by
      have hz := ih prev hprev y
      change f (Additive.ofMul (P (QuotientGroup.mk' _
        (Subgroup.inclusion (term_succ_le Q j) y)))) = 0 at hz
      rw [twoLayerPower_mk] at hz
      change characterOnTerm f (Additive.ofMul (y ^ Q)) = 0 at hz
      rw [ofMul_pow, map_nsmul] at hz
      exact hz
    exact kills_successor_of_nsmul_eq_zero ψ hψ θ hθ f hf hzero x

/-- A twisted character on two layers factors uniquely through the first layer, and the
factored character has the same scalar equivariance on representatives. -/
theorem twistedCharacter_factors {Q j : ℕ} (hQ : Odd Q) (hj : 1 ≤ j)
    [Module (ZMod (Q ^ 2)) A]
    (ψ : Γ →* G ⧸ term (G := G) Q 1) (hψ : Function.Surjective ψ)
    (θ : Γ →* (ZMod (Q ^ 2))ˣ)
    (hθ : ∀ g, ∃ k : ZMod (Q ^ 2), (θ g : ZMod (Q ^ 2)) - 1 = k * (Q : ZMod (Q ^ 2)))
    (hneg : ∃ g, (θ g : ZMod (Q ^ 2)) = 1 - Q)
    (f : Additive (TwoLayers (G := G) Q j) →+ A)
    (hf : ∀ g c, ψ g = QuotientGroup.mk' (term Q 1) c → ∀ x : term (G := G) Q j,
      characterOnTerm f (Additive.ofMul (MulAut.conjNormal c x)) =
        (θ g : ZMod (Q ^ 2)) • characterOnTerm f (Additive.ofMul x)) :
    let N := (term (G := G) Q (j + 1)).subgroupOf (term (G := G) Q j)
    ∃! φ : Additive (Layer (G := G) Q j) →+ A,
      (∀ x : term (G := G) Q j,
        φ (Additive.ofMul (QuotientGroup.mk' N x)) = characterOnTerm f (Additive.ofMul x)) ∧
      (∀ g c, ψ g = QuotientGroup.mk' (term Q 1) c → ∀ x : term (G := G) Q j,
        φ (Additive.ofMul (QuotientGroup.mk' N (MulAut.conjNormal c x))) =
          (θ g : ZMod (Q ^ 2)) • φ (Additive.ofMul (QuotientGroup.mk' N x))) := by
  intro N
  let F := (characterOnTerm f).toMultiplicativeRight
  have hker : N ≤ F.ker := by
    intro x hx
    have hx' : x.val ∈ term Q (j + 1) := hx
    exact twistedCharacter_kills_next_layer hQ hj ψ hψ θ hθ hneg f hf ⟨x.val, hx'⟩
  let φ := (QuotientGroup.lift N F hker).toAdditiveLeft
  have hφ (x : term (G := G) Q j) :
      φ (Additive.ofMul (QuotientGroup.mk' N x)) = characterOnTerm f (Additive.ofMul x) :=
    congrArg Multiplicative.toAdd (QuotientGroup.lift_mk' N hker x)
  refine ⟨φ, ⟨hφ, ?_⟩, ?_⟩
  · intro g c hg x
    rw [hφ, hφ, hf g c hg x]
  · intro φ' hφ'
    apply AddMonoidHom.ext
    intro z
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective N z.toMul
    have hz := congrArg Additive.ofMul hx
    rw [ofMul_toMul] at hz
    rw [← hz, hφ, hφ'.1]

end JannsenWingberg.LowerQCentral
