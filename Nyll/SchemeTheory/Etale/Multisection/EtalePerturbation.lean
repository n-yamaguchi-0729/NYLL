/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.RingHom.Etale
import Mathlib.Algebra.CharP.Lemmas

/-!
# Perturbing an étale parameter in characteristic `p`

A lift of a `p`th power across a square-zero ideal can be computed by taking
the `p`th power of any lift. Thus the infinitesimal lifting problems for the
parameters `t` and `t - v^p` are equivalent.
-/

@[expose] public section

open Polynomial

namespace Algebra.EtaleMultisection

universe u v

variable {R : Type u} {B : Type v} [CommRing R] [CommRing B]

private lemma formallyEtale_iff_lift (e : R →+* B) :
    e.FormallyEtale ↔ ∀ ⦃C : Type max u v⦄ [CommRing C] (I : Ideal C), I ^ 2 = ⊥ →
      ∀ (a : R →+* C) (f : B →+* C ⧸ I), f.comp e = (Ideal.Quotient.mk I).comp a →
        ∃! g : B →+* C, g.comp e = a ∧ (Ideal.Quotient.mk I).comp g = f := by
  let := e.toAlgebra
  change FormallyEtale R B ↔ _
  rw [FormallyEtale.iff_comp_bijective]
  constructor
  · intro h C _ I hI a f hf
    let := a.toAlgebra
    let f' : B →ₐ[R] C ⧸ I := { toRingHom := f, commutes' := RingHom.congr_fun hf }
    obtain ⟨g, hg, hu⟩ := (Function.bijective_iff_existsUnique _).mp (h I hI) f'
    refine ⟨g.toRingHom, ⟨RingHom.ext g.commutes, congrArg AlgHom.toRingHom hg⟩, ?_⟩
    rintro l ⟨hl, he⟩
    let l' : B →ₐ[R] C := { toRingHom := l, commutes' := RingHom.congr_fun hl }
    exact congrArg AlgHom.toRingHom (hu l' (AlgHom.ext (fun b ↦ DFunLike.congr_fun he b)))
  · intro h C _ _ I hI
    rw [Function.bijective_iff_existsUnique]
    intro f
    obtain ⟨g, ⟨hg, he⟩, hu⟩ := h I hI (algebraMap R C) f.toRingHom (RingHom.ext f.commutes)
    let g' : B →ₐ[R] C := { toRingHom := g, commutes' := RingHom.congr_fun hg }
    refine ⟨g', AlgHom.ext (fun b ↦ DFunLike.congr_fun he b), ?_⟩
    intro l hl
    have e' := hu l.toRingHom ⟨RingHom.ext l.commutes, congrArg AlgHom.toRingHom hl⟩
    exact AlgHom.ext fun b ↦ DFunLike.congr_fun e' b

private lemma pow_eq_of_square_zero {C : Type*} [CommRing C] {p : ℕ} (hp : p.Prime)
    (hp0 : (p : C) = 0) {I : Ideal C} (hI : I ^ 2 = ⊥) {x y : C}
    (h : Ideal.Quotient.mk I x = Ideal.Quotient.mk I y) : x ^ p = y ^ p := by
  cases subsingleton_or_nontrivial C with
  | inl _ => exact Subsingleton.elim _ _
  | inr _ =>
    have : Fact p.Prime := ⟨hp⟩
    have : CharP C p := (CharP.charP_iff_prime_eq_zero hp).mpr hp0
    rw [← sub_eq_zero, ← sub_pow_char]
    exact Ideal.mem_bot.mp (hI ▸ (show (x - y) ^ p ∈ I ^ 2 from
      Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow (Ideal.Quotient.eq.mp h) p)))

variable [Algebra R B]

private lemma comp_aeval_eq_iff {C : Type*} [CommRing C] (g : B →+* C) (t : B)
    (a : R[X] →+* C) :
    g.comp (aeval (R := R) t).toRingHom = a ↔
      (∀ r : R, g (algebraMap R B r) = a (Polynomial.C r)) ∧ g t = a X := by
  constructor
  · intro h
    exact ⟨fun r ↦ by simpa using DFunLike.congr_fun h (Polynomial.C r),
      by simpa using DFunLike.congr_fun h X⟩
  · rintro ⟨h, ht⟩
    exact Polynomial.ringHom_ext (fun r ↦ by simpa using h r) (by simpa using ht)

private lemma formallyEtale_sub_pow {t : B} (h : (aeval (R := R) t).toRingHom.FormallyEtale)
    (v : B) {p : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0) :
    (aeval (R := R) (t - v ^ p)).toRingHom.FormallyEtale := by
  rw [formallyEtale_iff_lift] at h ⊢
  intro C _ I hI a f hf
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (I := I) (f v)
  let a' := eval₂RingHom (a.comp Polynomial.C) (a X + w ^ p)
  have ha (r : R) : a' (Polynomial.C r) = a (Polynomial.C r) := by
    change eval₂ _ _ (Polynomial.C r) = _
    rw [eval₂_C]
    rfl
  have haX : a' X = a X + w ^ p := eval₂_X ..
  have hf' : f.comp (aeval (R := R) t).toRingHom = (Ideal.Quotient.mk I).comp a' := by
    rw [comp_aeval_eq_iff] at hf ⊢
    refine ⟨fun r ↦ ?_, ?_⟩
    · rw [RingHom.comp_apply, ha]
      exact hf.1 r
    · rw [RingHom.comp_apply, haX, map_add, map_pow, hw, ← RingHom.comp_apply, ← hf.2,
        map_sub, map_pow, sub_add_cancel]
  have hpC : (p : C) = 0 := by rw [← map_natCast (a.comp Polynomial.C), hp0, map_zero]
  have eq (g : B →+* C) (hg : (Ideal.Quotient.mk I).comp g = f) :
      g.comp (aeval (R := R) (t - v ^ p)).toRingHom = a ↔
        g.comp (aeval (R := R) t).toRingHom = a' := by
    have hpw : g v ^ p = w ^ p := pow_eq_of_square_zero hp hpC hI
      ((DFunLike.congr_fun hg v).trans hw.symm)
    rw [comp_aeval_eq_iff, comp_aeval_eq_iff, map_sub, map_pow, hpw, haX, sub_eq_iff_eq_add]
    simp only [ha]
  obtain ⟨g, ⟨hg, he⟩, hu⟩ := h I hI a' f hf'
  exact ⟨g, ⟨(eq g he).mpr hg, he⟩, fun l hl ↦ hu l ⟨(eq l hl.2).mp hl.1, hl.2⟩⟩

/-- Subtracting a `p`th power from an étale parameter preserves étaleness. -/
theorem etale_sub_pow {t : B} (h : (aeval (R := R) t).toRingHom.Etale)
    (v : B) {p : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0) :
    (aeval (R := R) (t - v ^ p)).toRingHom.Etale := by
  have h₀ : (aeval (R := R) t).toRingHom.FormallyEtale := h.toAlgebra.formallyEtale
  have h₁ : FinitePresentation R B := by
    let φ := aeval (R := R) t
    let := φ.toRingHom.toAlgebra
    have : IsScalarTower R R[X] B := IsScalarTower.of_algebraMap_eq fun r ↦ (φ.commutes r).symm
    have : Etale R[X] B := h
    exact FinitePresentation.trans R R[X] B
  let ψ := aeval (R := R) (t - v ^ p)
  let := ψ.toRingHom.toAlgebra
  have : IsScalarTower R R[X] B := IsScalarTower.of_algebraMap_eq fun r ↦ (ψ.commutes r).symm
  exact ⟨formallyEtale_sub_pow h₀ v hp hp0,
    FinitePresentation.of_restrict_scalars_finitePresentation R R[X] B⟩

end Algebra.EtaleMultisection
