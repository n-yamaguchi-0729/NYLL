/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Ideal

/-! # Detecting equations on a principal open cover -/

public section

universe u v w

/-- An equation on a chart valid on a quotient after inverting the chart
parameter belongs to the extension of the kernel. -/
private theorem chartKernel {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (t : A) (J : Ideal (Localization.Away t))
    (valid : ∀ (χ : Localization.Away t →+* Localization.Away (f t)),
      χ.comp (algebraMap A (Localization.Away t)) =
        (algebraMap B (Localization.Away (f t))).comp f → J ≤ RingHom.ker χ) :
    J ≤ (RingHom.ker f).map (algebraMap A (Localization.Away t)) := by
  let g := (algebraMap B (Localization.Away (f t))).comp f
  have ht : IsUnit (g t) := IsLocalization.Away.algebraMap_isUnit (f t)
  let χ : Localization.Away t →+* Localization.Away (f t) := IsLocalization.Away.lift t ht
  have fac : χ.comp (algebraMap A (Localization.Away t)) = g :=
    IsLocalization.Away.lift_comp t ht
  have back : J.under A ≤ ((RingHom.ker f).map
      (algebraMap A (Localization.Away t))).under A := by
    intro x hx
    have killed : g x = 0 := by
      rw [← fac]
      exact valid χ fac hx
    obtain ⟨⟨_, n, rfl⟩, h⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (f t))
        (Localization.Away (f t)) (f x)).mp killed
    refine (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (Submonoid.powers t) (Localization.Away t) (RingHom.ker f) x).mpr ⟨t ^ n, ⟨n, rfl⟩, ?_⟩
    rw [RingHom.mem_ker, map_mul, map_pow]
    exact h
  have mapped := Ideal.map_mono (f := algebraMap A (Localization.Away t)) back
  rwa [IsLocalization.map_under (Submonoid.powers t) (Localization.Away t),
    IsLocalization.map_under (Submonoid.powers t) (Localization.Away t)] at mapped

/-- Equations representing a local property on a principal cover descend to
one ideal, obtained by intersecting finitely many kernels. -/
theorem Ideal.exists_forall_iff_map_eq_bot_of_forall_away
    (A : Type u) [CommRing A]
    (P : ∀ (A' : Type u) [CommRing A'], (A →+* A') → Prop)
    (hPmap : ∀ (A' A'' : Type u) [CommRing A'] [CommRing A''] (χ : A' →+* A'') (φ : A →+* A'),
      P A' φ → P A'' (χ.comp φ))
    (hPloc : ∀ (A' : Type u) [CommRing A'] (φ : A →+* A') (κ : Type u) (s : κ → A'),
      Ideal.span (Set.range s) = ⊤ →
      (∀ k, P (Localization.Away (s k)) ((algebraMap A' (Localization.Away (s k))).comp φ)) → P A'
        φ)
    (κ : Type u) (r : κ → A) (hr : Ideal.span (Set.range r) = ⊤)
    (K : ∀ i : κ, Ideal (Localization.Away (r i)))
    (hK : ∀ (i : κ) (A' : Type u) [CommRing A'] (χ : Localization.Away (r i) →+* A'),
      P A' (χ.comp (algebraMap A (Localization.Away (r i)))) ↔ Ideal.map χ (K i) = ⊥) :
    ∃ I : Ideal A, ∀ (A' : Type u) [CommRing A'] (φ : A →+* A'), P A' φ ↔ Ideal.map φ I = ⊥ := by
  classical
  obtain ⟨T, sub, top⟩ := (Ideal.span_eq_top_iff_finite _).mp hr
  let idx (t : T) := (sub t.property).choose
  let F := T.attach.image idx
  let q (j : κ) := (Ideal.Quotient.mk (K j)).comp (algebraMap A (Localization.Away (r j)))
  let ker (j : κ) := RingHom.ker (q j)
  have represents (j : κ) : P _ (q j) :=
    (hK j _ (Ideal.Quotient.mk (K j))).mpr (by
      rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker])
  have extend (i : κ) (S : Finset κ) :
      K i ≤ (S.inf ker).map (algebraMap A (Localization.Away (r i))) := by
    induction S using Finset.induction_on with
    | empty => rw [Finset.inf_empty, Ideal.map_top]; exact le_top
    | @insert j S _ ih =>
      rw [Finset.inf_insert, IsLocalization.map_inf (Submonoid.powers (r i))]
      refine le_inf (chartKernel (q j) _ _ ?_) ih
      intro χ comm
      rw [← Ideal.map_eq_bot_iff_le_ker, ← hK i _ χ, comm]
      exact hPmap _ _ _ _ (represents j)
  refine ⟨F.inf ker, fun B _ φ => ?_⟩
  constructor
  · intro property
    apply (Ideal.map_eq_bot_iff_le_ker φ).mpr
    intro x hx
    have cover : Ideal.span (φ '' (T : Set A)) = ⊤ := by
      rw [← Ideal.map_span, top, Ideal.map_top]
    apply RingHom.mem_ker.mpr
    apply Localization.algebraMap_injective_of_span_eq_top _ cover
    funext b
    obtain ⟨_, ⟨t, ht, rfl⟩⟩ := b
    let j := idx ⟨t, ht⟩
    have eq : r j = t := (sub ht).choose_spec
    have hit : x ∈ ker j := (show F.inf ker ≤ ker j from Finset.inf_le
      (show j ∈ F from Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩)) hx
    have inJ : algebraMap A (Localization.Away (r j)) x ∈ K j := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      exact hit
    let g := (algebraMap B (Localization.Away (φ t))).comp φ
    have unit : IsUnit (g (r j)) := by
      rw [eq]
      exact IsLocalization.Away.algebraMap_isUnit (φ t)
    let χ : Localization.Away (r j) →+* Localization.Away (φ t) :=
      IsLocalization.Away.lift (r j) unit
    have fac : χ.comp (algebraMap A (Localization.Away (r j))) = g :=
      IsLocalization.Away.lift_comp _ unit
    have killed : K j ≤ RingHom.ker χ := by
      rw [← Ideal.map_eq_bot_iff_le_ker, ← hK j _ χ, fac]
      exact hPmap _ _ _ _ property
    change g x = algebraMap B (Localization.Away (φ t)) 0
    rw [map_zero, ← fac]
    exact killed inJ
  · intro vanish
    have cover : Ideal.span (Set.range (φ ∘ r)) = ⊤ := by
      rw [Set.range_comp, ← Ideal.map_span, hr, Ideal.map_top]
    apply hPloc B φ κ (φ ∘ r) cover
    intro i
    let g := (algebraMap B (Localization.Away (φ (r i)))).comp φ
    have unit : IsUnit (g (r i)) := IsLocalization.Away.algebraMap_isUnit (φ (r i))
    let χ : Localization.Away (r i) →+* Localization.Away (φ (r i)) :=
      IsLocalization.Away.lift (r i) unit
    have fac : χ.comp (algebraMap A (Localization.Away (r i))) = g :=
      IsLocalization.Away.lift_comp _ unit
    change P _ g
    rw [← fac, hK i _ χ]
    apply bot_unique
    refine (Ideal.map_mono (f := χ) (extend i F)).trans ?_
    rw [Ideal.map_map, fac]
    unfold g
    rw [← Ideal.map_map, vanish, Ideal.map_bot]

namespace MvPolynomial

attribute [local instance] algebraMvPolynomial

/-- Membership in a polynomial ideal can be checked after localizing the
coefficient ring on a basic-open cover. -/
theorem mem_ideal_iff_forall_map_mem_map_localizationAway
    {σ : Type v} (A : Type u) [CommRing A] {ι : Type w}
    (r : ι → A) (hr : Ideal.span (Set.range r) = ⊤)
    (I : Ideal (MvPolynomial σ A)) (f : MvPolynomial σ A) :
    f ∈ I ↔ ∀ i : ι,
      MvPolynomial.map (algebraMap A (Localization.Away (r i))) f ∈
        Ideal.map (MvPolynomial.map (algebraMap A (Localization.Away (r i)))) I := by
  refine ⟨fun h _ => Ideal.mem_map_of_mem _ h, fun h => ?_⟩
  have cover : Ideal.span (C (σ := σ) '' Set.range r) = ⊤ := by
    rw [← Ideal.map_span, hr, Ideal.map_top]
  let D := Submodule.colon I ({f} : Set (MvPolynomial σ A))
  suffices D = ⊤ by
    have one : 1 ∈ D := by rw [this]; exact Submodule.mem_top
    rw [show D = Submodule.colon I {f} from rfl, Submodule.mem_colon_singleton, one_smul] at one
    exact one
  by_contra bad
  obtain ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, disj⟩ :=
    Ideal.exists_disjoint_powers_of_span_eq_top _ cover D bad
  let B := MvPolynomial σ (Localization.Away (r i))
  have : IsLocalization (Submonoid.powers (C (σ := σ) (r i))) B := by
    rw [← Submonoid.map_powers (C (σ := σ))]
    exact MvPolynomial.isLocalization (Submonoid.powers (r i)) (Localization.Away (r i))
  obtain ⟨m, hm, mul⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (Submonoid.powers (C (σ := σ) (r i))) B I f).mp (by
      simpa only [B, MvPolynomial.algebraMap_def] using h i)
  exact Set.disjoint_left.mp disj (Submodule.mem_colon_singleton.mpr mul) hm

end MvPolynomial
