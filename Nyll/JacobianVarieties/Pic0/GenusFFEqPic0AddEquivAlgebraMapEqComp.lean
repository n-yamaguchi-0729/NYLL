/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Pic0.EquivAddEquivMkEqSmulRingEquiv
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions

/-! # Genus and degree-zero classes after a change of coefficients -/

public section

namespace AlgebraicCurve

variable {k K F : Type*} [Field k] [Field K] [Field F] [Algebra K F] [Algebra k F]

private theorem diagonal_test (x : repartitions k F) :
    x ∈ repartitionsOf (0 : Divisor k F) ⊔ principalRepartitions k F ↔
      ∃ f : F, ∀ v : Place k F, x.val v - f ∈ v.toValuationSubring := by
  have test (a : repartitions k F) :
      a ∈ repartitionsOf (0 : Divisor k F) ↔ ∀ v : Place k F, a.val v ∈ v.toValuationSubring := by
    change (∀ v : Place k F, v.adicValuation (a.val v) ≤ WithZero.exp (0 : ℤ)) ↔ _
    simp only [WithZero.exp_zero, Place.mem_iff_adicValuation_le_one]
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    obtain ⟨f, eq⟩ := mem_principalRepartitions_iff.mp hb
    refine ⟨f, fun v => ?_⟩
    change a.val v + b.val v - f ∈ v.toValuationSubring
    rw [eq, add_sub_cancel_right]
    exact (test a).mp ha v
  · rintro ⟨f, hf⟩
    let b := algebraMap F (repartitions k F) f
    exact ⟨x - b, (test _).mpr hf, b, mem_principalRepartitions_iff.mpr ⟨f, rfl⟩,
      sub_add_cancel x b⟩

private theorem reindex (Φ : Place k F ≃ Place K F)
    (integral : ∀ v (f : F), f ∈ (Φ v).toValuationSubring ↔ f ∈ v.toValuationSubring) :
    ∃ u : repartitions k F ≃ₐ[F] repartitions K F,
      ∀ a v, (u a).val (Φ v) = a.val v := by
  let t : (Place k F → F) ≃ₐ[F] (Place K F → F) :=
    { toFun := fun a => a ∘ Φ.symm
      invFun := fun b => b ∘ Φ
      left_inv := fun a => funext fun v => congrArg a (Φ.symm_apply_apply v)
      right_inv := fun b => funext fun w => congrArg b (Φ.apply_symm_apply w)
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have image : (repartitions k F).map t.toAlgHom = repartitions K F := by
    unfold repartitions
    rw [AlgHom.map_adjoin]
    congr 1
    ext b
    have poles : {v : Place k F | ¬v.adicValuation (b (Φ v)) ≤ 1} =
        Φ ⁻¹' {w : Place K F | ¬w.adicValuation (b w) ≤ 1} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, ← Place.mem_iff_adicValuation_le_one,
        integral]
    constructor
    · rintro ⟨a, ha, ha'⟩
      have eq : a = b ∘ Φ := t.injective (ha'.trans (t.apply_symm_apply b).symm)
      subst a
      change {v : Place k F | ¬v.adicValuation (b (Φ v)) ≤ 1}.Finite at ha
      rw [poles] at ha
      exact (ha.image Φ).subset fun w hw => by
        obtain ⟨v, rfl⟩ := Φ.surjective w
        exact ⟨v, hw, rfl⟩
    · intro hb
      refine ⟨t.symm b, ?_, t.apply_symm_apply b⟩
      change {v : Place k F | ¬v.adicValuation (b (Φ v)) ≤ 1}.Finite
      rw [poles]
      exact Set.Finite.preimage Φ.injective.injOn hb
  refine ⟨((repartitions k F).equivMapOfInjective t.toAlgHom t.injective).trans
    (Subalgebra.equivOfEq _ _ image), fun a v => ?_⟩
  change a.val (Φ.symm (Φ v)) = _
  rw [Equiv.symm_apply_apply]

theorem genusFF_eq_and_nonempty_pic0_addEquiv_of_algebraMap_eq_comp
    (k K F : Type*) [Field k] [Field K] [Field F] [Algebra K F] [Algebra k F]
    (e : k ≃+* K) (he : algebraMap k F = (algebraMap K F).comp e.toRingHom) :
    genusFF k F = genusFF K F ∧ Nonempty (Pic0 k F ≃+ Pic0 K F) := by
  have base (c : k) : algebraMap k F c = algebraMap K F (e c) := DFunLike.congr_fun he c
  obtain ⟨Φ, _, orders, degrees⟩ :=
    Place.exists_equiv_comap_eq_and_ord_eq_and_deg_eq_of_ringEquiv e (RingEquiv.refl F) base
  obtain ⟨ψ, _⟩ := Pic0.ofPlaceEquiv (RingEquiv.refl F) Φ orders degrees
  refine ⟨?_, ⟨ψ⟩⟩
  have integral (v : Place k F) (f : F) :
      f ∈ (Φ v).toValuationSubring ↔ f ∈ v.toValuationSubring := by
    rw [Place.integral_iff_order, Place.integral_iff_order, show (Φ v).ord f = _ from orders v f]
  obtain ⟨u, eval⟩ := reindex Φ integral
  let S := (repartitionsOf (0 : Divisor k F) ⊔ principalRepartitions k F).toAddSubgroup
  let T := (repartitionsOf (0 : Divisor K F) ⊔ principalRepartitions K F).toAddSubgroup
  have compatible (a : repartitions k F) : u a ∈ T ↔ a ∈ S := by
    refine (diagonal_test (u a)).trans (Iff.trans ?_ (diagonal_test a).symm)
    refine exists_congr fun f => ?_
    rw [Φ.surjective.forall]
    simp only [eval, integral]
  have image : S.map u.toAddEquiv.toAddMonoidHom = T := by
    ext b
    obtain ⟨a, rfl⟩ := u.surjective b
    constructor
    · rintro ⟨x, hx, eq⟩
      exact (compatible a).mpr (u.injective eq ▸ hx)
    · exact fun h => ⟨a, (compatible a).mp h, rfl⟩
  let j : H1 (0 : Divisor k F) ≃+ H1 (0 : Divisor K F) :=
    QuotientAddGroup.congr S T u.toAddEquiv image
  have linear (c : k) (x : H1 (0 : Divisor k F)) : j (c • x) = e c • j x := by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have eq : u (c • a) = e c • u a := by
      apply Subtype.ext
      funext w
      obtain ⟨v, rfl⟩ := Φ.surjective w
      change (u (c • a)).val (Φ v) = e c • (u a).val (Φ v)
      rw [eval, eval]
      change c • a.val v = e c • a.val v
      rw [Algebra.smul_def, Algebra.smul_def, base]
    rw [← Submodule.Quotient.mk_smul]
    exact congrArg (fun b : repartitions K F =>
      (Submodule.Quotient.mk b : H1 (0 : Divisor K F))) eq
  simpa only [genusFF, Module.finrank, Cardinal.toNat_lift] using
    congrArg Cardinal.toNat (lift_rank_eq_of_equiv_equiv (⇑e) j e.bijective linear)

end AlgebraicCurve
