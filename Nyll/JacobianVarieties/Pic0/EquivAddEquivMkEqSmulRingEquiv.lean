/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.Restriction.EquivComapEqOrdEqDegEq

/-! # Equivariance of divisor classes under field automorphisms -/

public section

namespace AlgebraicCurve.Pic0
open scoped Pointwise

private theorem image_eq {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (S : AddSubgroup A) (T : AddSubgroup B)
    (test : ∀ a, e a ∈ T ↔ a ∈ S) : S.map e.toAddMonoidHom = T := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (test x).mpr hx
  · intro hy
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨x, (test x).mp hy, rfl⟩

/-- Transport divisor classes through any place equivalence preserving degrees
and the orders of the corresponding rational functions. -/
theorem ofPlaceEquiv {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
    [Algebra K F] [Algebra K' F'] (φ : F ≃+* F') (Φ : Place K F ≃ Place K' F')
    (orders : ∀ v f, (Φ v).ord (φ f) = v.ord f)
    (degrees : ∀ v, (Φ v).deg = v.deg) :
    ∃ e : Pic0 K F ≃+ Pic0 K' F', ∀ D : Divisor.degZero (K := K) (F := F),
      ∃ h : Finsupp.mapDomain Φ D.val ∈ Divisor.degZero (K := K') (F := F'),
        e (mk D) = mk ⟨_, h⟩ := by
  let perm : Divisor K F ≃+ Divisor K' F' := Finsupp.domCongr Φ
  have coeff (D : Divisor K F) : perm D = Finsupp.mapDomain Φ D := by
    ext w
    obtain ⟨v, rfl⟩ := Φ.surjective w
    change D (Φ.symm (Φ v)) = _
    rw [Equiv.symm_apply_apply, Finsupp.mapDomain_apply_of_injective Φ.injective]
  have degree (D : Divisor K F) : Divisor.degree (perm D) = Divisor.degree D := by
    rw [coeff, Divisor.degree_sum, Divisor.degree_sum]
    change (Finsupp.mapDomain Φ D).sum (fun w n => n * (w.deg : ℤ)) = _
    rw [Finsupp.sum_mapDomain_index_inj Φ.injective]
    simp only [degrees, Finsupp.sum]
  have zero := image_eq perm Divisor.degZero Divisor.degZero (fun D => by
    rw [Divisor.mem_degZero, Divisor.mem_degZero, degree])
  let restricted := (perm.addSubgroupMap Divisor.degZero).trans (AddEquiv.addSubgroupCongr zero)
  have atPlace (D : Divisor.degZero (K := K) (F := F)) (v : Place K F) :
      (restricted D).val (Φ v) = D.val v := by
    change D.val (Φ.symm (Φ v)) = _
    rw [Equiv.symm_apply_apply]
  have relations := image_eq restricted (degreeRelations K F) (degreeRelations K' F') (by
    intro D
    change Divisor.IsPrincipal (restricted D).val ↔ Divisor.IsPrincipal D.val
    constructor
    · rintro ⟨g, hg, eq⟩
      obtain ⟨f, rfl⟩ := φ.surjective g
      exact ⟨f, (map_ne_zero φ).mp hg, fun v =>
        (atPlace D v).symm.trans ((eq (Φ v)).trans (orders v f))⟩
    · rintro ⟨f, hf, eq⟩
      refine ⟨φ f, (map_ne_zero φ).mpr hf, fun w => ?_⟩
      obtain ⟨v, rfl⟩ := Φ.surjective w
      rw [atPlace, eq, orders])
  refine ⟨QuotientAddGroup.congr _ _ restricted relations, fun D => ?_⟩
  have mem : Finsupp.mapDomain Φ D.val ∈ Divisor.degZero := by
    rw [← coeff, Divisor.mem_degZero, degree]
    exact D.property
  exact ⟨mem, congrArg mk (show restricted D = ⟨_, mem⟩ from Subtype.ext (coeff D.val))⟩

theorem exists_equiv_addEquiv_mk_eq_and_smul_of_ringEquiv
    {K K' F F' : Type} [Field K] [Field K'] [Field F] [Field F'] [Algebra K F] [Algebra K' F']
    (e : K ≃+* K') (φ : F ≃+* F') (hφ : ∀ a : K, φ (algebraMap K F a) = algebraMap K' F' (e a)) :
    ∃ (Φ : Place K F ≃ Place K' F') (Ψ : Pic0 K F ≃+ Pic0 K' F'),
      (∀ v : Place K F, (Φ v).toValuationSubring = v.toValuationSubring.comap φ.symm.toRingHom) ∧
      (∀ D : Divisor.degZero (K := K) (F := F),
        ∃ hD : Finsupp.mapDomain Φ (D : Divisor K F) ∈ Divisor.degZero (K := K') (F := F'),
          Ψ (Pic0.mk D) = Pic0.mk ⟨_, hD⟩) ∧
      (∀ (σ : F ≃ₐ[K] F) (σ' : F' ≃ₐ[K'] F'), (∀ f : F, φ (σ f) = σ' (φ f)) →
        ∀ x : Pic0 K F, Ψ (σ • x) = σ' • Ψ x) := by
  obtain ⟨Φ, ring, orders, degrees⟩ :=
    Place.exists_equiv_comap_eq_and_ord_eq_and_deg_eq_of_ringEquiv e φ hφ
  obtain ⟨ψ, classes⟩ := ofPlaceEquiv φ Φ orders degrees
  refine ⟨Φ, ψ, ring, classes, ?_⟩
  intro σ τ intertwine x
  have commute : Φ ∘ (fun v : Place K F => σ • v) = (fun w : Place K' F' => τ • w) ∘ Φ := by
    funext v
    change Φ (σ • v) = τ • Φ v
    apply Place.ext
    ext y
    obtain ⟨z, rfl⟩ := φ.surjective y
    obtain ⟨f, rfl⟩ := σ.surjective z
    rw [Place.integral_iff_order, Place.integral_iff_order, orders, Place.ord_smul,
      intertwine, Place.ord_smul, orders]
  obtain ⟨D, rfl⟩ := mk_surjective x
  obtain ⟨hD, value⟩ := classes D
  obtain ⟨hs, shifted⟩ := classes (degZeroSMulHom σ D)
  rw [smul_mk, shifted, value, smul_mk]
  apply congrArg mk
  apply Subtype.ext
  change Finsupp.mapDomain Φ (σ • D.val) = τ • Finsupp.mapDomain Φ D.val
  rw [Divisor.smul_def, Divisor.smul_def, ← Finsupp.mapDomain_comp,
    ← Finsupp.mapDomain_comp, commute]

end AlgebraicCurve.Pic0
