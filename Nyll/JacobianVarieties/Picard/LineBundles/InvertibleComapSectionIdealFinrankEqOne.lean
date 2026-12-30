/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.LineBundles.ComapSectionIdealEqTopFinrankEqZero

/-! # The section divisor has rank one on the component containing its support -/

public section

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace AlgebraicGeometry.RelPicard

/-- On a chart with zero defining ideal the closed subscheme is the entire chart. -/
theorem Component.fullChart {X : Scheme.{u}} (J : X.IdealSheafData)
    (V : X.affineOpens) (zero : J.ideal V = ⊥) :
    IsOpenImmersion ((J.subschemeι ⁻¹ᵁ V.val).ι ≫ J.subschemeι) ∧
      (V.val : Set X) ⊆ Set.range J.subschemeι := by
  let i := J.subschemeι
  have : IsIso (i.app V.val) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    refine ⟨?_, J.subschemeι_app_surjective V⟩
    exact (RingHom.injective_iff_ker_eq_bot _).mpr
      ((Scheme.IdealSheafData.ker_subschemeι_app J V).trans zero)
  have aff := V.property.preimage i
  have formula : i ∣_ V.val =
    aff.isoSpec.hom ≫ Spec.map (i.app V.val) ≫ V.property.isoSpec.inv := by
    rw [← cancel_mono V.property.isoSpec.hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, IsAffineOpen.isoSpec_hom aff, IsAffineOpen.isoSpec_hom V.property,
      Scheme.Opens.toSpecΓ_naturality]
  have : IsIso (i ∣_ V.val) := by rw [formula]; infer_instance
  constructor
  · rw [← morphismRestrict_ι]
    infer_instance
  · intro x hx
    let z : V.val := ⟨x, hx⟩
    refine ⟨(i ⁻¹ᵁ V.val).ι (inv (i ∣_ V.val) z), ?_⟩
    change (inv (i ∣_ V.val) ≫ (i ⁻¹ᵁ V.val).ι ≫ i) z = x
    rw [← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
    rfl

theorem isInvertible_comap_sectionIdeal_and_finrank_eq_one_of_ideal_eq_bot
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsSeparated c]
    (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    (σ : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (hσ : Set.range σ.val ⊆ (U : Set C))
    {k : Type u} [Field k] (t : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (J : (pullback c t).IdealSheafData)
    (hJ : ∃ V : (pullback c t).affineOpens,
      Set.range (rigSection c t σ) ⊆ ((V : (pullback c t).Opens) : Set ↥(pullback c t)) ∧
        J.ideal V = ⊥) :
    ((sectionIdeal c σ t).comap J.subschemeι).IsInvertible ∧
      IsFinite (((sectionIdeal c σ t).comap J.subschemeι).subschemeι ≫ J.subschemeι ≫
        pullback.snd c t) ∧
      ∀ q : Spec (CommRingCat.of k),
        (((sectionIdeal c σ t).comap J.subschemeι).subschemeι ≫ J.subschemeι ≫
          pullback.snd c t).finrank q = 1 := by
  obtain ⟨V, covers, zero⟩ := hJ
  obtain ⟨immersion, range⟩ := Component.fullChart J V zero
  obtain ⟨D, eq, graph⟩ := Component.sectionFamily c σ t
  have inside := graph.le.trans covers
  have line := isInvertible_sectionIdeal_of_range_subset c σ U hσ t
  rw [← eq] at line ⊢
  exact ⟨Component.line J.subschemeι V.val line inside,
    Component.lengthOnComponent J.subschemeι V.val range
      (p := pullback.snd c t) rfl inside (n := 1) ⟨D.isFinite, D.finrank_eq⟩⟩

end AlgebraicGeometry.RelPicard
