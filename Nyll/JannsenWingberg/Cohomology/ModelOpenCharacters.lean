/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.SetTheory.Cardinal.Finite
public import Nyll.ProCGroups.Topologies.Conjugation
public import Nyll.JannsenWingberg.Lifting.SplitCharacters
public import Nyll.JannsenWingberg.Presentation.ModelTame
public import Nyll.JannsenWingberg.Presentation.FiniteExtensionModelTame
public import Nyll.JannsenWingberg.Tame.TameCharacters

/-!
# Scalar characters of open subgroups of the model

The tame part contributes `p` choices. The wild part is counted by equivariant homomorphisms
into the functions on the finite tame quotient.
-/

@[expose] public section

namespace JannsenWingberg.Model

private theorem card_splitPreimage_characters {E : Type*} {T : Type*} {A : Type*}
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Group T] [TopologicalSpace T]
    [CommGroup A] [TopologicalSpace A] [ContinuousMul A]
    (π : E →ₜ* T) (s : T →ₜ* E) (hs : π.comp s = ContinuousMonoidHom.id T)
    (ρ : T →* MulAut π.toMonoidHom.ker) (hρ : ∀ t, ρ t = MulAut.conjNormal (s t))
    (J : Subgroup T) [J.Normal] :
    Nat.card (↥(J.comap π.toMonoidHom) →ₜ* A) =
      Nat.card (J →ₜ* A) * Nat.card {ψ : π.toMonoidHom.ker →ₜ* ((T ⧸ J) → A) //
        ∀ (t : T) (x : π.toMonoidHom.ker) (δ : T ⧸ J),
          ψ (ρ t x) δ = ψ x (δ * QuotientGroup.mk' J t)} := by
  let P := π.toMonoidHom.ker
  let q := QuotientGroup.mk' J
  let I := {χ : P →ₜ* A // ∀ t : J, ∀ x : P, χ (MulAut.conjNormal (s t.val) x) = χ x}
  let I' := {χ : P →ₜ* A // ∀ t : q.ker, ∀ x : P, χ (ρ t.val x) = χ x}
  let eI : I ≃ I' :=
    { toFun := fun c => ⟨c.val, fun t x => by
        have ht : t.val ∈ J := (QuotientGroup.eq_one_iff t.val).mp (MonoidHom.mem_ker.mp t.property)
        rw [hρ]
        exact c.property ⟨t.val, ht⟩ x⟩
      invFun := fun c => ⟨c.val, fun t x => by
        have ht : t.val ∈ q.ker :=
          MonoidHom.mem_ker.mpr ((QuotientGroup.eq_one_iff t.val).mpr t.property)
        have he := c.property ⟨t.val, ht⟩ x
        change c.val (ρ t.val x) = c.val x at he
        rwa [hρ] at he⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  have hContinuous (t : T) : Continuous (ρ t : P → P) := by
    rw [hρ]
    exact (ProCGroups.Subgroup.conjNormalContinuousMulEquiv P (s t)).continuous_toFun
  let e := splitCharacterEquiv (A := A) π s hs J
  let e' := invariantCharacterEquivRightTranslation (B := A) ρ hContinuous q
    (QuotientGroup.mk'_surjective J)
  calc
    _ = Nat.card (I × (J →ₜ* A)) := Nat.card_congr e
    _ = Nat.card I * Nat.card (J →ₜ* A) := Nat.card_prod _ _
    _ = Nat.card (J →ₜ* A) * Nat.card I := Nat.mul_comm _ _
    _ = _ := congrArg ((Nat.card (J →ₜ* A)) * ·) (Nat.card_congr (eI.trans e'))

/-- The model character count on an open tame preimage reduces to the wild equivariant
homomorphism count with coefficients in the right-translation module. -/
theorem card_openTamePreimage_characters_eq (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
    (J : OpenNormalSubgroup (TamePresentation.Carrier p)) :
    let P := (tameProjection p h).toMonoidHom.ker
    let Δ := TamePresentation.Carrier p ⧸ (J : Subgroup (TamePresentation.Carrier p))
    let q := QuotientGroup.mk' (J : Subgroup (TamePresentation.Carrier p))
    Nat.card (↥((J : Subgroup _).comap (tameProjection p h).toMonoidHom) →ₜ*
      Multiplicative (ZMod p)) =
      p * Nat.card {ψ : P →ₜ* (Δ → Multiplicative (ZMod p)) //
        ∀ (t : TamePresentation.Carrier p) (x : P) (δ : Δ),
          ψ (tameAction p h t x) δ = ψ x (δ * q t)} := by
  intro P Δ q
  let C := Multiplicative (ZMod p)
  let Q := {ψ : P →ₜ* (Δ → C) // ∀ (t : TamePresentation.Carrier p) (x : P) (δ : Δ),
    ψ (tameAction p h t x) δ = ψ x (δ * q t)}
  have hBase : Nat.card (J →ₜ* C) = p :=
    TamePresentation.card_openSubgroup_characters p p dvd_rfl J.toOpenSubgroup
  calc
    _ = Nat.card (J →ₜ* C) * Nat.card Q :=
      card_splitPreimage_characters (A := C) (tameProjection p h) (tameSection p h)
        (tameProjection_comp_tameSection p h) (tameAction p h) (fun _ => rfl) (J : Subgroup _)
    _ = p * Nat.card Q := congrArg (· * Nat.card Q) hBase

end JannsenWingberg.Model

namespace JannsenWingberg.FiniteExtensionModel

/-- For the full finite-extension model, the original split tame projection separates
integral characters into their unramified coordinate and wild right-translation data.
The coefficient exponent is independent of the depth in the defining relator. -/
theorem card_integral_openTamePreimage_characters_eq
    (p : ℕ) [Fact p.Prime] (f n depth s : ℕ) (hf : 0 < f)
    (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
    (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f))) :
    let P := (tameProjection p f n depth g β a b hf).toMonoidHom.ker
    let Δ := TamePresentation.Carrier (p ^ f) ⧸ (J : Subgroup _)
    let q := QuotientGroup.mk' (J : Subgroup (TamePresentation.Carrier (p ^ f)))
    Nat.card (↥((J : Subgroup _).comap
        (tameProjection p f n depth g β a b hf).toMonoidHom) →ₜ*
      Multiplicative (ZMod (p ^ s))) =
      (p ^ s) * Nat.card {ψ : P →ₜ* (Δ → Multiplicative (ZMod (p ^ s))) //
        ∀ (t : TamePresentation.Carrier (p ^ f)) (x : P) (δ : Δ),
          ψ (MulAut.conjNormal (tameSection p f n depth g β a b t) x) δ =
            ψ x (δ * q t)} := by
  intro P Δ q
  let C := Multiplicative (ZMod (p ^ s))
  let π := tameProjection p f n depth g β a b hf
  let j := tameSection p f n depth g β a b
  let ρ : TamePresentation.Carrier (p ^ f) →* MulAut P :=
    (MulAut.conjNormal : Carrier p f n depth g β a b →* MulAut P).comp j.toMonoidHom
  let W := {ψ : P →ₜ* (Δ → C) //
    ∀ (t : TamePresentation.Carrier (p ^ f)) (x : P) (δ : Δ),
      ψ (ρ t x) δ = ψ x (δ * q t)}
  have hBase : Nat.card (J →ₜ* C) = p ^ s :=
    TamePresentation.card_openSubgroup_integral_characters p (p ^ f) s
      (dvd_pow_self p hf.ne') J.toOpenSubgroup
  calc
    _ = Nat.card (J →ₜ* C) * Nat.card W :=
      Model.card_splitPreimage_characters (A := C) π j
        (tameProjection_comp_tameSection p f n depth g β a b hf) ρ (fun _ => rfl)
        (J : Subgroup _)
    _ = (p ^ s) * Nat.card W := congrArg (· * Nat.card W) hBase

end JannsenWingberg.FiniteExtensionModel
