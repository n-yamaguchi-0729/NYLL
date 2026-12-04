/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.AdicCompletion.Algebra

/-! # Ring equivalences on adic completions -/

@[expose] public section

noncomputable section

namespace AdicCompletion

universe u v

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
  (I : Ideal R) (J : Ideal S) (e : R ≃+* S) (he : I.map e.toRingHom = J)

private def quotientPowEquiv (n : ℕ) :
    R ⧸ I ^ n ≃+* S ⧸ J ^ n :=
  Ideal.quotientEquiv _ _ e ((congrArg (fun P : Ideal S => P ^ n) he.symm).trans
    (Ideal.map_pow e.toRingHom I n).symm)

private theorem quotientPowEquiv_factor {m n : ℕ} (h : m ≤ n) (x : R ⧸ I ^ n) :
    Ideal.Quotient.factorPow J h (quotientPowEquiv I J e he n x) =
      quotientPowEquiv I J e he m (Ideal.Quotient.factorPow I h x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

private theorem quotientPowEquiv_symm_factor {m n : ℕ} (h : m ≤ n) (x : S ⧸ J ^ n) :
    Ideal.Quotient.factorPow I h ((quotientPowEquiv I J e he n).symm x) =
      (quotientPowEquiv I J e he m).symm (Ideal.Quotient.factorPow J h x) := by
  apply (quotientPowEquiv I J e he m).injective
  rw [← quotientPowEquiv_factor I J e he h,
    RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

private theorem evalₐ_factorPow'
    {A : Type*} [CommRing A] (K : Ideal A) {m n : ℕ} (h : m ≤ n) (x : AdicCompletion K A) :
    Ideal.Quotient.factorPow K h (evalₐ K n x) = evalₐ K m x := by
  obtain ⟨a, ha⟩ := mk_surjective K A x
  have hn := (congrArg (evalₐ K n) ha).symm.trans (evalₐ_mk K n a)
  have hm := (congrArg (evalₐ K m) ha).symm.trans (evalₐ_mk K m a)
  have hq := a.mk_eq_mk h
  have hK : (K ^ m • (⊤ : Submodule A A)) = K ^ m := Ideal.mul_top _
  have h' : Ideal.Quotient.mk (K ^ m) (a n) = Ideal.Quotient.mk (K ^ m) (a m) := by
    change Submodule.Quotient.mk (p := (K ^ m : Ideal A)) (a n) =
      Submodule.Quotient.mk (p := (K ^ m : Ideal A)) (a m)
    exact hK ▸ hq
  exact (congrArg (Ideal.Quotient.factorPow K h) hn).trans (h'.trans hm.symm)

include he in
/-- A ring equivalence carrying one ideal onto the other transports actual completions. -/
theorem exists_ringEquivOfIdealMap :
    ∃ E : AdicCompletion I R ≃+* AdicCompletion J S,
      ∀ x : R, E (of I R x) = of J S (e x) := by
  let q := quotientPowEquiv I J e he
  let f (n : ℕ) := (q n).toRingHom.comp (evalₐ I n).toRingHom
  let g (n : ℕ) := (q n).symm.toRingHom.comp (evalₐ J n).toRingHom
  have hf {m n : ℕ} (h : m ≤ n) : (Ideal.Quotient.factorPow J h).comp (f n) = f m := by
    apply RingHom.ext
    intro x
    change Ideal.Quotient.factorPow J h (q n (evalₐ I n x)) = q m (evalₐ I m x)
    rw [quotientPowEquiv_factor I J e he h, evalₐ_factorPow' I h]
  have hg {m n : ℕ} (h : m ≤ n) : (Ideal.Quotient.factorPow I h).comp (g n) = g m := by
    apply RingHom.ext
    intro x
    change Ideal.Quotient.factorPow I h ((q n).symm (evalₐ J n x)) = (q m).symm (evalₐ J m x)
    rw [quotientPowEquiv_symm_factor I J e he h, evalₐ_factorPow' J h]
  let H := liftRingHom J f hf
  let G := liftRingHom I g hg
  have hleft (x : AdicCompletion I R) : G (H x) = x := by
    apply ext_evalₐ
    intro n
    change evalₐ I n (liftRingHom I g hg (liftRingHom J f hf x)) = _
    rw [evalₐ_liftRingHom]
    change (q n).symm (evalₐ J n (liftRingHom J f hf x)) = _
    rw [evalₐ_liftRingHom]
    exact (q n).symm_apply_apply (evalₐ I n x)
  have hright (x : AdicCompletion J S) : H (G x) = x := by
    apply ext_evalₐ
    intro n
    change evalₐ J n (liftRingHom J f hf (liftRingHom I g hg x)) = _
    rw [evalₐ_liftRingHom]
    change q n (evalₐ I n (liftRingHom I g hg x)) = _
    rw [evalₐ_liftRingHom]
    exact (q n).apply_symm_apply (evalₐ J n x)
  let E : AdicCompletion I R ≃+* AdicCompletion J S :=
    { H with invFun := G, left_inv := hleft, right_inv := hright }
  refine ⟨E, ?_⟩
  intro x
  apply ext_evalₐ
  intro n
  change evalₐ J n (liftRingHom J f hf (of I R x)) = evalₐ J n (of J S (e x))
  rw [evalₐ_liftRingHom, evalₐ_of]
  change q n (evalₐ I n (of I R x)) = _
  rw [evalₐ_of]
  rfl

end AdicCompletion
