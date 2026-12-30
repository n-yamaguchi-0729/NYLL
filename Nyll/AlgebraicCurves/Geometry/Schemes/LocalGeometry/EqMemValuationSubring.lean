/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

import Nyll.SchemeTheory.FunctionFields.AffineFunctionFieldNaturality

/-! # Centres of valuations and separatedness -/

@[expose] public section

namespace AlgebraicGeometry.Scheme

open CategoryTheory IsLocalRing TopologicalSpace

universe u

/-- Membership in the valuation ring and contraction of its maximal ideal
together express the existence of a local factorization. -/
theorem valuationFactor_iff {R K : Type u} [CommRing R] [IsLocalRing R] [Field K]
    (V : ValuationSubring K) (g : R →+* K) :
    (∃ a : CommRingCat.of R ⟶ CommRingCat.of V, IsLocalHom a.hom ∧
      a ≫ CommRingCat.ofHom (algebraMap V K) = CommRingCat.ofHom g) ↔
    (∀ r, g r ∈ V) ∧ (∀ r ∈ maximalIdeal R, g r ∈ V.nonunits) := by
  constructor
  · rintro ⟨a, ha, e⟩
    have value (r : R) : g r = (a.hom r : K) :=
      congrArg (fun m => m.hom r) e.symm
    refine ⟨fun r => (value r).symm ▸ (a.hom r).property, ?_⟩
    intro r hr
    rw [value, ValuationSubring.coe_mem_nonunits_iff]
    exact map_nonunit a.hom r hr
  · rintro ⟨mem, nonunit⟩
    let a : R →+* V := g.codRestrict V mem
    refine ⟨CommRingCat.ofHom a, ⟨fun r unit => ?_⟩, ?_⟩
    · by_contra bad
      exact (ValuationSubring.coe_mem_nonunits_iff.mp
        (show (a r : K) ∈ V.nonunits from nonunit r bad)) unit
    · ext r
      rfl

theorem eq_of_forall_mem_valuationSubring_of_isSeparated
    {O : Type u} [CommRing O] {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of O)) [IsSeparated f]
    (V : ValuationSubring X.functionField) (c₁ c₂ : X)
    (h₁ : ∀ s : X.presheaf.stalk c₁, algebraMap (X.presheaf.stalk c₁) X.functionField s ∈ V)
    (h₁' : ∀ s ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk c₁),
      algebraMap (X.presheaf.stalk c₁) X.functionField s ∈ V.nonunits)
    (h₂ : ∀ s : X.presheaf.stalk c₂, algebraMap (X.presheaf.stalk c₂) X.functionField s ∈ V)
    (h₂' : ∀ s ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk c₂),
      algebraMap (X.presheaf.stalk c₂) X.functionField s ∈ V.nonunits) :
    c₁ = c₂ := by
  let E := SpecToEquivOfLocalRing X (CommRingCat.of V)
  let j := Spec.map (CommRingCat.ofHom (algebraMap V X.functionField))
  have : IsDominant j :=
    ⟨Hom.affineSpecMap_denseRange_of_injective _ (IsFractionRing.injective V X.functionField)⟩
  have generic (c : X) (a : X.presheaf.stalk c ⟶ CommRingCat.of V) (ha : IsLocalHom a.hom)
      (e : a ≫ CommRingCat.ofHom (algebraMap V X.functionField) =
        CommRingCat.ofHom (algebraMap (X.presheaf.stalk c) X.functionField)) :
      j ≫ E.symm ⟨c, a, ha⟩ = X.fromSpecStalk (genericPoint X) := by
    change j ≫ Spec.map a ≫ X.fromSpecStalk c = _
    unfold j
    rw [← Spec.map_comp_assoc, e]
    exact SpecMap_stalkSpecializes_fromSpecStalk
      (genericPoint_specializes c)
  obtain ⟨a, ha, ea⟩ := (valuationFactor_iff V
    (algebraMap (X.presheaf.stalk c₁) X.functionField)).mpr ⟨h₁, h₁'⟩
  obtain ⟨b, hb, eb⟩ := (valuationFactor_iff V
    (algebraMap (X.presheaf.stalk c₂) X.functionField)).mpr ⟨h₂, h₂'⟩
  have same := (generic c₁ a ha ea).trans (generic c₂ b hb eb).symm
  have base : E.symm ⟨c₁, a, ha⟩ ≫ f = E.symm ⟨c₂, b, hb⟩ ≫ f := by
    apply ext_of_isDominant j
    rw [← Category.assoc, same, Category.assoc]
  exact congrArg Sigma.fst
    (E.symm.injective (ext_of_isDominant_of_isSeparated f base j same))

end AlgebraicGeometry.Scheme
