/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.AlgebraicCurves.Cohomology.Cech.Maps
public import Nyll.AlgebraicCurves.Places.Restriction.RestrictionComposition

import Nyll.AlgebraicCurves.Cohomology.CechH1ToH1Bijective

/-! # Pullback reflects equality for an isomorphism of function fields -/

public section

namespace AlgebraicCurve

theorem cechH1.pullbackAlong_injective_of_bijective
    {K F F₁ : Type*} [Field K] [Field F] [Algebra K F] [Field F₁] [Algebra K F₁]
    (θ : F →ₐ[K] F₁) (hθ : θ.toRingHom.IsIntegral) (hbij : Function.Bijective θ)
    (S T : Set (Place K F)) : Function.Injective (cechH1.pullbackAlong θ hθ S T) := by
  let e := AlgEquiv.ofBijective θ hbij
  have integral : e.symm.toAlgHom.toRingHom.IsIntegral :=
    RingHom.isIntegral_of_surjective _ e.symm.surjective
  have descend (U : Set (Place K F)) {x : F₁}
      (hx : x ∈ lSpaceOn (Place.restrictAlong θ hθ ⁻¹' U) (0 : Divisor K F₁)) :
      e.symm x ∈ lSpaceOn U (0 : Divisor K F) := by
    apply Place.mem_lSpaceOn_zero_iff_forall_mem.mpr
    intro v hv
    let w := v.restrictAlong e.symm.toAlgHom integral
    have eq : w.restrictAlong θ hθ = v := by
      apply Place.ext
      apply ValuationSubring.ext
      intro y
      change e.symm (e y) ∈ v.toValuationSubring ↔ y ∈ v.toValuationSubring
      rw [e.symm_apply_apply]
    exact Place.mem_lSpaceOn_zero_iff_forall_mem.mp hx w
      (show w.restrictAlong θ hθ ∈ U from eq.symm ▸ hv)
  let inverse : CechTransfer (Place.restrictAlong θ hθ ⁻¹' S)
    (Place.restrictAlong θ hθ ⁻¹' T) S T :=
    ⟨e.symm.toLinearMap, descend S, descend T, descend (S ∩ T)⟩
  exact ((CechTransfer.pull θ hθ S T).leftInverse inverse e.symm_apply_apply).injective

theorem cechH1ToH1_mk_eq_of_cechH1ToH1_pullbackAlong_mk_eq
    {K : Type*} {F F₁ : Type*} [Field K] [Field F] [Algebra K F] [Field F₁] [Algebra K F₁]
    (θ : F →ₐ[K] F₁) (hθ : θ.toRingHom.IsIntegral) (hbij : Function.Bijective θ)
    {S₀ S₁ : Set (Place K F)} (hS : S₀ ∪ S₁ = Set.univ)
    (a b : ↥(lSpaceOn (S₀ ∩ S₁) (0 : Divisor K F)))
    (h : cechH1ToH1 (preimage_restrictAlong_union_eq_univ θ hθ hS) 0
        (cechH1.pullbackAlong θ hθ S₀ S₁ (Submodule.Quotient.mk a)) =
      cechH1ToH1 (preimage_restrictAlong_union_eq_univ θ hθ hS) 0
        (cechH1.pullbackAlong θ hθ S₀ S₁ (Submodule.Quotient.mk b))) :
    cechH1ToH1 hS 0 (Submodule.Quotient.mk a) = cechH1ToH1 hS 0 (Submodule.Quotient.mk b) :=
  congrArg (cechH1ToH1 hS 0) (cechH1.pullbackAlong_injective_of_bijective θ hθ hbij S₀ S₁
    (cechH1ToH1_injective (preimage_restrictAlong_union_eq_univ θ hθ hS) 0 h))

end AlgebraicCurve
