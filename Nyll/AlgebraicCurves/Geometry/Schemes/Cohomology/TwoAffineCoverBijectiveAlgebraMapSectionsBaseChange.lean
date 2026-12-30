/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.RingTheory.Flat.Prod
public import Mathlib.Util.WithWeakNamespace
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.RingTheory.TensorProduct.Basic
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverToH0Bijective
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverBaseChangeIsosStructureSheaf
public import Nyll.AlgebraicCurves.Cohomology.Cech.BaseChange.TwoChartCechTwoTermComplexKerMapBaseChangeBijective
public import Nyll.AlgebraicCurves.Cohomology.Cech.BaseChange.CoherentBaseChangeTwoTermComplexProjectiveKer
public import Mathlib.RingTheory.LocalProperties.Exactness
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.OrzechProperty
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech

import Nyll.SchemeTheory.RingTheory.LinearAlgebra.InvertibleModules
import StacksFrontier.AlgebraicGeometry.BaseAdicFiltration.Basic

/-! # Global functions in a family with one-dimensional degree-zero fibres

The kernel of the two-term model is a line. It remains a line after arbitrary
base change, and its algebra structure then identifies it with the base ring.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits

private theorem invertible_extended_kernel
    {R P Q : Type u} [CommRing R] [IsNoetherianRing R] [IsReduced R]
    [AddCommGroup P] [Module R P] [Module.Flat R P]
    [AddCommGroup Q] [Module R Q] [Module.Flat R Q]
    (d : P →ₗ[R] Q) [Module.Finite R (LinearMap.ker d)]
    [Module.Finite R (Q ⧸ LinearMap.range d)]
    (rank : ∀ (K : Type u) [Field K] [Algebra R K],
      Module.finrank K (LinearMap.ker (d.baseChange K)) = 1)
    (A : Type u) [CommRing A] [Algebra R A] :
    Module.Invertible A (LinearMap.ker (d.baseChange A)) := by
  obtain ⟨model, i, j, square, universal⟩ :=
    TwoChartCech.exists_twoTermComplex_kerMapBaseChange_bijective d
  obtain ⟨projective, compare, fibres⟩ :=
    TwoChartCech.projective_ker_of_isReduced_of_kerMapBaseChange_bijective
      model i j square universal (n := 1) (fun p => rank p.asIdeal.ResidueField)
  have : Module.Invertible R (LinearMap.ker d) := by
    apply invertible_of_finite_projective_rankAtStalk_one
    funext p
    exact (Module.rankAtStalk_eq (R := R) (M := LinearMap.ker d) p).trans (fibres p)
  exact Module.Invertible.congr (LinearEquiv.ofBijective _ (compare A))

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

theorem bijective_algebraMap_sections_baseChange_of_isReduced
    {R : Type u} [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R]
    {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R)) [Flat c]
    (hfin : Module.Finite R (𝒱.structureSheafSections c).H0 ∧ Module.Finite R
        (𝒱.structureSheafSections c).H1)
    (hH0 : ∀ (K : Type u) [Field K] [Algebra R K],
      Module.finrank K (LinearMap.ker ((𝒱.structureSheafSections c).cechDiff.baseChange K)) = 1)
    (A : Type u) [CommRing A] [Algebra R A] :
    let := algebraOfHom (Limits.pullback.snd c (specMap R A)) ⊤
    Function.Bijective (algebraMap A Γ(Limits.pullback c (specMap R A), ⊤)) := by
  intro sections
  let D := 𝒱.structureSheafSections c
  have : Module.Flat R D.M0 :=
    Stacks.BaseAdicFiltration.flat_sections_of_flat c ⟨_, 𝒱.isAffineOpen_U0⟩
  have : Module.Flat R D.M1 :=
    Stacks.BaseAdicFiltration.flat_sections_of_flat c ⟨_, 𝒱.isAffineOpen_U1⟩
  have : Module.Flat R D.M01 :=
    Stacks.BaseAdicFiltration.flat_sections_of_flat c ⟨_, 𝒱.isAffineOpen_inf⟩
  have : Module.Flat R (D.M0 × D.M1) := Module.Flat.prod
  have : Module.Finite R (LinearMap.ker D.cechDiff) := hfin.1
  have : Module.Finite R (D.M01 ⧸ LinearMap.range D.cechDiff) := hfin.2
  have : Module.Invertible A (LinearMap.ker (D.cechDiff.baseChange A)) :=
    invertible_extended_kernel D.cechDiff hH0 A
  obtain ⟨_, _, _, kernel, _⟩ := 𝒱.exists_baseChangeIsos_structureSheaf c A
  let q := Limits.pullback.snd c (specMap R A)
  let global := LinearEquiv.ofBijective ((𝒱.pullback c A).toH0 q)
    (toH0_bijective (𝒱.pullback c A) q)
  have : Module.Invertible A Γ(Limits.pullback c (specMap R A), ⊤) :=
    Module.Invertible.congr (kernel.trans global.symm)
  exact (Module.Invertible.algEquivOfRing A Γ(Limits.pullback c (specMap R A), ⊤)).bijective

end AlgebraicGeometry.Scheme.TwoAffineOpenCover
