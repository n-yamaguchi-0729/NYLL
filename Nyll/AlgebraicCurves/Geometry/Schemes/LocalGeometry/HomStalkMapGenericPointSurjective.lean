/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.RingTheory.KrullDimension.Zero

/-!
# Stalk maps to the function field
-/

@[expose] public section

namespace AlgebraicGeometry.Scheme.Hom

universe u

open CategoryTheory

/-- A representation by fractions of the images of sections gives surjectivity on the stalk. -/
theorem stalkMap_genericPoint_surjective_of_forall_exists_div
    {Y Z : Scheme.{u}} [IsIntegral Y] (f : Y ⟶ Z) (V : Z.Opens) (hV : f (genericPoint Y) ∈ V)
    (hgen : ∀ x : Y.functionField, ∃ a b : Γ(Z, V),
      Y.presheaf.germ (f ⁻¹ᵁ V) (genericPoint Y) hV (f.app V b) ≠ 0 ∧
        x * Y.presheaf.germ (f ⁻¹ᵁ V) (genericPoint Y) hV (f.app V b) =
          Y.presheaf.germ (f ⁻¹ᵁ V) (genericPoint Y) hV (f.app V a)) :
    Function.Surjective (f.stalkMap (genericPoint Y)) := by
  intro x
  obtain ⟨a, b, hb, hx⟩ := hgen x
  let ga := Z.presheaf.germ V (f (genericPoint Y)) hV a
  let gb := Z.presheaf.germ V (f (genericPoint Y)) hV b
  have hga : f.stalkMap (genericPoint Y) ga = Y.presheaf.germ (f ⁻¹ᵁ V) (genericPoint Y) hV (f.app
    V a) :=
    Scheme.Hom.germ_stalkMap_apply f V (genericPoint Y) hV a
  have hgb : f.stalkMap (genericPoint Y) gb = Y.presheaf.germ (f ⁻¹ᵁ V) (genericPoint Y) hV (f.app
    V b) :=
    Scheme.Hom.germ_stalkMap_apply f V (genericPoint Y) hV b
  have hgb₀ : f.stalkMap (genericPoint Y) gb ≠ 0 := hgb.trans_ne hb
  have hunit : IsUnit gb :=
    (isUnit_map_iff (f.stalkMap (genericPoint Y)).hom gb).mp (isUnit_iff_ne_zero.mpr hgb₀)
  refine ⟨ga * ↑(hunit.unit⁻¹), mul_right_cancel₀ hb ?_⟩
  calc
    f.stalkMap (genericPoint Y) (ga * ↑(hunit.unit⁻¹)) *
        Y.presheaf.germ (f ⁻¹ᵁ V) (genericPoint Y) hV (f.app V b) =
        f.stalkMap (genericPoint Y) ga := by
      rw [← hgb, ← map_mul, mul_assoc, IsUnit.val_inv_mul, mul_one]
    _ = _ := hga.trans hx.symm

/-- If the target point has a reduced stalk and has only itself as a generization,
the fraction representation makes the stalk map an isomorphism. -/
theorem isIso_stalkMap_genericPoint_of_isReduced_of_forall_specializes_of_forall_exists_div
    {Y Z : Scheme.{u}} [IsIntegral Y] (f : Y ⟶ Z)
    (hred : _root_.IsReduced (Z.presheaf.stalk (f (genericPoint Y))))
    (hmax : ∀ z : Z, z ⤳ f (genericPoint Y) → z = f (genericPoint Y))
    (V : Z.Opens) (hV : f (genericPoint Y) ∈ V)
    (hgen : ∀ x : Y.functionField, ∃ a b : Γ(Z, V),
      Y.presheaf.germ (f ⁻¹ᵁ V) (genericPoint Y) hV (f.app V b) ≠ 0 ∧
        x * Y.presheaf.germ (f ⁻¹ᵁ V) (genericPoint Y) hV (f.app V b) =
          Y.presheaf.germ (f ⁻¹ᵁ V) (genericPoint Y) hV (f.app V a)) :
    IsIso (f.stalkMap (genericPoint Y)) := by
  let ζ := f (genericPoint Y)
  have eq_closedPoint (q : PrimeSpectrum (Z.presheaf.stalk ζ)) :
      q = IsLocalRing.closedPoint (Z.presheaf.stalk ζ) := by
    have hq : Z.fromSpecStalk ζ q ∈ Set.range (Z.fromSpecStalk ζ) := ⟨q, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hq
    exact (Z.fromSpecStalk ζ).isEmbedding.injective
      ((hmax _ hq).trans Scheme.fromSpecStalk_closedPoint.symm)
  have hSub : Subsingleton (PrimeSpectrum (Z.presheaf.stalk ζ)) :=
    ⟨fun p q => (eq_closedPoint p).trans (eq_closedPoint q).symm⟩
  have : _root_.IsReduced (Z.presheaf.stalk ζ) := hred
  have hfield : IsField (Z.presheaf.stalk ζ) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mp hSub
  have hinj : Function.Injective (f.stalkMap (genericPoint Y)) := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff,
      ← IsLocalRing.isField_iff_maximalIdeal_eq.mp hfield]
    exact IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _)
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨hinj, stalkMap_genericPoint_surjective_of_forall_exists_div f V hV hgen⟩

end AlgebraicGeometry.Scheme.Hom
