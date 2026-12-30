/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.BaseChange.CoherentBaseChangeFamily
public import Nyll.AlgebraicCurves.Cohomology.Cech.BaseChange.TwoChartCechTwoTermComplexKerMapBaseChangeBijective
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Nyll.SchemeTheory.Cohomology.Sheaves.CoherentBaseChange

public import Mathlib.RingTheory.TensorProduct.Finite

/-! # Realizing the pullback of the kernel rank on affine charts -/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

namespace CoherentBaseChange.TwoTermComplex

variable {R : Type u} [CommRing R] (G : TwoTermComplex.{u, u} R)

/-- Extend both terms and the differential by scalars. -/
noncomputable def extendTo (S : Type u) [CommRing S] [Algebra R S] : TwoTermComplex.{u, u} S where
  C0 := S ⊗[R] G.C0
  C1 := S ⊗[R] G.C1
  d := G.d.baseChange S

theorem fibre_extendTo (S : Type u) [CommRing S] [Algebra R S] (q : PrimeSpectrum S) :
    G.fibreH0 (PrimeSpectrum.comap (algebraMap R S) q) = (G.extendTo S).fibreH0 q := by
  let p := PrimeSpectrum.comap (algebraMap R S) q
  let φ := Ideal.ResidueField.mapₐ p.asIdeal q.asIdeal (Algebra.ofId R S) rfl
  let : Algebra p.asIdeal.ResidueField q.asIdeal.ResidueField := φ.toRingHom.toAlgebra
  have : IsScalarTower R p.asIdeal.ResidueField q.asIdeal.ResidueField :=
    IsScalarTower.of_algHom φ
  obtain ⟨e, _⟩ := TwoChartCech.nonempty_kerBaseChangeTowerEquiv G.d S q.asIdeal.ResidueField
  exact (TwoChartCech.finrank_ker_baseChange_eq_of_field_extension G.d
    p.asIdeal.ResidueField q.asIdeal.ResidueField).trans e.symm.finrank_eq

/-- Family obtained from the two charts after base change. -/
noncomputable def familyOver {T : Scheme.{u}} (f : T ⟶ Spec (.of R)) : FibreH0Family T :=
  FibreH0Family.ofLocal (fun x => G.fibreH0 (f.base x)) fun U aff => by
    let φ := Spec.preimage (aff.fromSpec ≫ f)
    let : Algebra R Γ(T, U) := φ.hom.toAlgebra
    refine ⟨G.extendTo Γ(T, U), fun x => ?_⟩
    have point : (show PrimeSpectrum R from f.base x.val) =
        PrimeSpectrum.comap (algebraMap R Γ(T, U)) (aff.primeIdealOf x) := by
      change f.base x.val = (Spec.map φ).base (aff.primeIdealOf x)
      rw [show Spec.map φ = aff.fromSpec ≫ f from Spec.map_preimage _, Scheme.Hom.comp_base]
      erw [TopCat.comp_app, aff.fromSpec_primeIdealOf x]
    exact (congrArg G.fibreH0 point).trans (G.fibre_extendTo Γ(T, U) (aff.primeIdealOf x))

end CoherentBaseChange.TwoTermComplex

theorem TwoChartCech.exists_fibreH0Family
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {C0 C1 : Type u} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
    [Module.Flat R C0] [Module.Flat R C1] (d : C0 →ₗ[R] C1)
    [Module.Finite R (LinearMap.ker d)] [Module.Finite R (C1 ⧸ LinearMap.range d)]
    {T : Scheme.{u}} (f : T ⟶ Spec (.of R)) :
    ∃ F : CoherentBaseChange.FibreH0Family T,
      ∀ x : T, let _ := (f.base x).isPrime; F.h0 x =
        Module.finrank (f.base x).asIdeal.ResidueField
          (LinearMap.ker (d.baseChange (f.base x).asIdeal.ResidueField)) := by
  obtain ⟨G, a, b, square, universal⟩ :=
    TwoChartCech.exists_twoTermComplex_kerMapBaseChange_bijective d
  refine ⟨G.familyOver f, fun x => ?_⟩
  let p : PrimeSpectrum R := f.base x
  exact (LinearEquiv.ofBijective
    (TwoChartCech.kerMapBaseChange G.d d a b square p.asIdeal.ResidueField)
    (universal p.asIdeal.ResidueField)).finrank_eq
