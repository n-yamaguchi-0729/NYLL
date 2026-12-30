/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

import Nyll.AlgebraicCurves.Geometry.Schemes.LocalGeometry.EqMemValuationSubring

/-! # The centre of a valuation above the closed point -/

@[expose] public section

namespace AlgebraicGeometry.Scheme

open CategoryTheory IsLocalRing TopologicalSpace

universe u

theorem exists_eq_closedPoint_and_forall_mem_of_valuationSubring
    {O : Type u} [CommRing O] [IsLocalRing O] {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of O)) [UniversallyClosed f]
    (V : ValuationSubring X.functionField)
    (hOV : ∀ a : O, (X.presheaf.germ ⊤ (genericPoint X) trivial).hom
      (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of O)).inv a)) ∈ V)
    (hmV : ∀ a ∈ IsLocalRing.maximalIdeal O, (X.presheaf.germ ⊤ (genericPoint X) trivial).hom
      (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of O)).inv a)) ∈ V.nonunits) :
    ∃ c : X, f.base c = IsLocalRing.closedPoint O ∧
      (∀ s : X.presheaf.stalk c, algebraMap (X.presheaf.stalk c) X.functionField s ∈ V) ∧
      (∀ s ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk c),
        algebraMap (X.presheaf.stalk c) X.functionField s ∈ V.nonunits) := by
  let η := genericPoint X
  let ρ : CommRingCat.of O ⟶ X.functionField :=
    (ΓSpecIso (.of O)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ η trivial
  obtain ⟨a, ha, factor⟩ := (valuationFactor_iff V ρ.hom).mpr ⟨hOV, hmV⟩
  let j := CommRingCat.ofHom (algebraMap V X.functionField)
  have square : X.fromSpecStalk η ≫ f = Spec.map j ≫ Spec.map a := by
    have comp : a ≫ j = ρ := factor
    rw [← Spec.map_comp, comp]
    unfold ρ
    rw [Spec.map_comp, Spec.map_comp, ← fromSpecStalk_toSpecΓ, Category.assoc,
      Category.assoc, ← toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id]
  let D : ValuativeCommSq f :=
    { R := V
      K := X.functionField
      i₁ := X.fromSpecStalk η
      i₂ := Spec.map a
      commSq := ⟨square⟩ }
  have lifts : ValuativeCriterion.Existence f := by
    have proper : UniversallyClosed f := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at proper
    exact proper.1
  obtain ⟨l, left, right⟩ := (lifts D).exists_lift
  change Spec.map j ≫ l = X.fromSpecStalk η at left
  change l ≫ f = Spec.map a at right
  let E := SpecToEquivOfLocalRing X (CommRingCat.of V)
  obtain ⟨⟨x, b, hb⟩, rfl⟩ := E.symm.surjective l
  change Spec.map j ≫ Spec.map b ≫ X.fromSpecStalk x = X.fromSpecStalk η at left
  change (Spec.map b ≫ X.fromSpecStalk x) ≫ f = Spec.map a at right
  refine ⟨x, ?_, (valuationFactor_iff V
    (algebraMap (X.presheaf.stalk x) X.functionField)).mp ⟨b, hb, ?_⟩⟩
  · have pt := congrArg (fun g : Spec (.of V) ⟶ Spec (.of O) => g (closedPoint V)) right
    change f (X.fromSpecStalk x (Spec.map b (closedPoint V))) = Spec.map a (closedPoint V) at pt
    erw [Spec_closedPoint (f := b), fromSpecStalk_closedPoint, Spec_closedPoint (f := a)] at pt
    exact pt
  · apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk x)).mp
    rw [Spec.map_comp, Category.assoc, left]
    exact (SpecMap_stalkSpecializes_fromSpecStalk
      (genericPoint_specializes x)).symm

end AlgebraicGeometry.Scheme
