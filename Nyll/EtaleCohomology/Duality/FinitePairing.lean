/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.WayOutPairing
public import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finite.Basic

/-!
# Finiteness from perfect duality with prime field coefficients

For proper support the same duality statement applies in both orders of
the complementary degrees. The direct sum of the two groups is therefore
isomorphic to its algebraic dual. This argument uses neither a finiteness
input nor graded commutativity of the Yoneda product.
-/

public section

open CategoryTheory CategoryTheory.Abelian

namespace EtaleCohomology.Duality

variable {ℓ : ℕ} [Fact ℓ.Prime]

private theorem annihilated_of_dual {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A ≃+ (B →+ ZMod ℓ)) (x : A) : ℓ • x = 0 := by
  apply f.injective
  rw [map_nsmul, map_zero]
  ext y
  exact ZModModule.char_nsmul_eq_zero ℓ (f x y)

private noncomputable def dualEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module (ZMod ℓ) A] [Module (ZMod ℓ) B]
    (f : A ≃+ (B →+ ZMod ℓ)) : A ≃ₗ[ZMod ℓ] Module.Dual (ZMod ℓ) B :=
  let a := f.trans (AddMonoidHom.toZModLinearMapEquiv (M := B) (M₁ := ZMod ℓ) ℓ)
  a.toLinearEquiv (ZMod.map_smul a)

private theorem finite_of_linear_duality {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module (ZMod ℓ) A] [Module (ZMod ℓ) B]
    (f : A ≃+ (B →+ ZMod ℓ)) (g : B ≃+ (A →+ ZMod ℓ)) : Finite A := by
  let fa := dualEquiv f
  let gb := dualEquiv g
  let e := ((LinearEquiv.prodComm (ZMod ℓ) A B).trans (gb.prodCongr fa)).trans
    (Module.dualProdDualEquivDual (ZMod ℓ) A B)
  have : FiniteDimensional (ZMod ℓ) (A × B) :=
    Basis.linearEquiv_dual_iff_finiteDimensional.mp ⟨e⟩
  have : Finite (A × B) := Module.finite_of_finite (ZMod ℓ)
  exact Finite.of_surjective Prod.fst (fun a => ⟨(a, (0 : B)), rfl⟩)

private theorem finite_of_mutual_duality {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A ≃+ (B →+ ZMod ℓ)) (g : B ≃+ (A →+ ZMod ℓ)) : Finite A := by
  let ma : Module (ZMod ℓ) A := AddCommGroup.zmodModule (annihilated_of_dual f)
  let mb : Module (ZMod ℓ) B := AddCommGroup.zmodModule (annihilated_of_dual g)
  exact finite_of_linear_duality f g

/-- A perfect trace on the unit in all complementary degrees implies that
each Ext group up to the trace degree is finite. -/
theorem finite_ext_of_isDualityPerfect {C : Type*} [Category* C] [Abelian C] [HasExt C]
    {O : C} {n : ℕ} {t : Ext O O n →+ ZMod ℓ} (h : Ext.IsDualityPerfect O O n t O)
    {i : ℕ} (hi : i ≤ n) : Finite (Ext O O i) :=
  finite_of_mutual_duality (AddEquiv.ofBijective _ (h i (n - i) (by omega)))
    (AddEquiv.ofBijective _ (h (n - i) i (by omega)))

end EtaleCohomology.Duality
