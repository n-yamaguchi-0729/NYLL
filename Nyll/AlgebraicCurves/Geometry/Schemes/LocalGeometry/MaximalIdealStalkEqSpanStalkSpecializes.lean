/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.RingTheory.Localization.Ideal
import StacksFrontier.AlgebraicGeometry.Scheme.Points.StalkSpecialization

/-!
# maximal Ideal stalk eq span stalk Specializes of ker stalk Map eq span
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

/-- A principal kernel at the closed point of a local domain generates the maximal ideal
after specialization to its generic point. -/
theorem AlgebraicGeometry.maximalIdeal_stalk_eq_span_stalkSpecializes_of_ker_stalkMap_eq_span
    {A : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] {X : Scheme.{u}} (c : X ⟶ Spec
      (CommRingCat.of A))
    (σ : Spec (CommRingCat.of A) ⟶ X) (_hσ : σ ≫ c = 𝟙 _)
    (t : X.presheaf.stalk (σ.base (IsLocalRing.closedPoint A)))
    (ht : RingHom.ker (σ.stalkMap (IsLocalRing.closedPoint A)).hom = Ideal.span {t}) :
    IsLocalRing.maximalIdeal (X.presheaf.stalk (σ.base (genericPoint ↥(Spec (CommRingCat.of A))))) =
      Ideal.span {(X.presheaf.stalkSpecializes
        (((genericPoint_specializes (IsLocalRing.closedPoint A)).map σ.continuous) :
          σ.base (genericPoint ↥(Spec (CommRingCat.of A))) ⤳ σ.base (IsLocalRing.closedPoint
            A))).hom t} := by
  let Y := Spec (CommRingCat.of A)
  let η : Y := genericPoint Y
  let z : Y := IsLocalRing.closedPoint A
  have h : η ⤳ z := genericPoint_specializes z
  let specialize := (X.presheaf.stalkSpecializes (h.map σ.continuous)).hom
  let specializeBase := (Y.presheaf.stalkSpecializes h).hom
  let atGeneric := (σ.stalkMap η).hom
  let atClosed := (σ.stalkMap z).hom
  let m := IsLocalRing.maximalIdeal (X.presheaf.stalk (σ η))
  let p := m.comap specialize
  let : Algebra (X.presheaf.stalk (σ z)) (X.presheaf.stalk (σ η)) := specialize.toAlgebra
  have : IsLocalization p.primeCompl (X.presheaf.stalk (σ η)) :=
    Stacks.StalkSpecialization.isLocalization_atPrime_stalkSpecializes (h.map σ.continuous)
  have hm : IsLocalRing.maximalIdeal (Y.presheaf.stalk η) = ⊥ :=
    IsLocalRing.isField_iff_maximalIdeal_eq.mp (Field.toIsField Y.functionField)
  have hker : RingHom.ker atGeneric = m :=
    calc
      RingHom.ker atGeneric = (IsLocalRing.maximalIdeal (Y.presheaf.stalk η)).comap atGeneric :=
        congrArg (Ideal.comap atGeneric) hm.symm
      _ = m := IsLocalRing.maximalIdeal_comap (σ.stalkMap η).hom
  have hinj : Function.Injective specializeBase :=
    IsFractionRing.injective (Y.presheaf.stalk z) Y.functionField
  have hcomm : atGeneric.comp specialize = specializeBase.comp atClosed :=
    congrArg CommRingCat.Hom.hom (σ.stalkSpecializes_stalkMap η z h)
  have hp : p = Ideal.span {t} := by
    change m.comap specialize = _
    rw [← hker, RingHom.comap_ker, hcomm, RingHom.ker_comp_of_injective atClosed hinj]
    exact ht
  change m = Ideal.span {specialize t}
  calc
    m = p.map specialize :=
      (IsLocalization.map_under (M := p.primeCompl) (X.presheaf.stalk (σ η)) m).symm
    _ = Ideal.span {specialize t} := by rw [hp, Ideal.map_span, Set.image_singleton]
