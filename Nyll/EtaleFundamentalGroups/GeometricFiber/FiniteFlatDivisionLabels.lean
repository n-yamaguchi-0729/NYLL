/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.FiniteFlatDivisionSpectrum
public import Nyll.AbelianVarieties.Reduction.FiniteFlatTorsionReduction

/-!
# Geometric labels on the original multiplication kernel

The coordinate equivalence commutes with valuation reduction even when
the group is not proper. A surjective invariant residue label lifts to a
finite flat quotient, with its generic labels computed on actual torsion.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra WithConv ProCGroups IsLocalRing
open scoped FiniteGroupFunctions

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

variable {R B : Type u} [CommRing R] [CommRing B] [HopfAlgebra R B]
variable {J : Scheme.{u}} {f : J ⟶ Spec (.of R)}
variable (G : RelativeGroupLaw R f) (hc : G.IsCommutative) (n : ℕ+)
variable (e : ∀ (T : Type u) [CommRing T] [Algebra R T],
  Additive (WithConv (B →ₐ[R] T)) ≃+ torsionLevel (G.AlgPoints hc T) n)
variable (he : ∀ (T T' : Type u) [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
  (a : T →ₐ[R] T') (φ : WithConv (B →ₐ[R] T)),
  (e T' (Additive.ofMul (toConv (a.comp φ.ofConv)))).val =
    AlgPoints.map a (e T (Additive.ofMul φ)).val)
variable {Ω : Type u} [Field Ω] (V : ValuationSubring Ω)
variable [Algebra R Ω] [Algebra R V] [IsScalarTower R V Ω]
variable [Algebra R (ResidueField V)] [IsScalarTower R V (ResidueField V)]
variable [Module.Finite R B] [IsFinite (G.schemeKerStr n)]

local notation "κ" => ResidueField V

include he in
/-- Reduction agrees with the geometric residue of the same Hopf point
under the original torsion coordinates. -/
theorem divisionSpectrum_reduction (x : WithConv (B →ₐ[R] Ω)) :
    torsionValuationReduction V G hc n (e Ω (Additive.ofMul x)) =
      e κ (Additive.ofMul (HopfAlgebra.valuationPointReduction V x)) := by
  let i := IsScalarTower.toAlgHom R V Ω
  let r := IsScalarTower.toAlgHom R V κ
  let z := SchemeTheory.integralPointLift R V Ω B x.ofConv
  have hi : i.comp z = x.ofConv := AlgHom.ext fun b =>
    SchemeTheory.integralPointLift_evaluation R V Ω B x.ofConv b
  have h₀ : e Ω (Additive.ofMul x) =
      torsionLevelMap (AlgPoints.map i) n (e V (Additive.ofMul (toConv z))) := by
    apply Subtype.ext
    have h := he V Ω i (toConv z)
    rw [hi, toConv_ofConv] at h
    exact h
  rw [h₀, torsionValuationReduction_map]
  exact Subtype.ext (he V κ r (toConv z)).symm

variable [IsDomain R] [Module.Flat R B] [HenselianLocalRing R]
variable [PerfectField (ResidueField R)] [Algebra (ResidueField R) (ResidueField V)]
variable [IsScalarTower R (ResidueField R) (ResidueField V)]
variable [IsSepClosed (ResidueField V)] [IsGalois (ResidueField R) (ResidueField V)]
variable {C : Type u} [AddCommGroup C] [Fintype C]

local notation "P" => Multiplicative C

include he in
/-- The lifted bialgebra quotient records the given labels on both
geometric fibres through the actual torsion coordinates. -/
theorem exists_divisionSpectrum_quotient (s : torsionLevel (G.AlgPoints hc κ) n →+ C)
    (hs : Function.Surjective s)
    (hinv : ∀ (σ : κ ≃ₐ[ResidueField R] κ) (x : torsionLevel (G.AlgPoints hc κ) n),
      s (torsionLevelMap (AlgPoints.map (σ.restrictScalars R).toAlgHom) n x) = s x) :
    ∃ q : (P → R) →ₐc[R] B,
      (∀ x : WithConv (B →ₐ[R] κ), x.ofConv.comp q.toAlgHom =
        FiniteGroupFunctions.evalHom (S := κ) R P
          (Multiplicative.ofAdd (s (e κ (Additive.ofMul x))))) ∧
      (∀ x : WithConv (B →ₐ[R] Ω), x.ofConv.comp q.toAlgHom =
        FiniteGroupFunctions.evalHom (S := Ω) R P (Multiplicative.ofAdd
          (s (torsionValuationReduction V G hc n (e Ω (Additive.ofMul x)))))) ∧
      let π := Spec.map (CommRingCat.ofHom q.toAlgHom.toRingHom)
      IsFinite π ∧ Flat π ∧ Surjective π := by
  let l := s.comp (e κ).toAddMonoidHom
  let χ : WithConv (B →ₐ[R] κ) →* P :=
    { toFun := fun x => Multiplicative.ofAdd (l (Additive.ofMul x))
      map_one' := congrArg Multiplicative.ofAdd l.map_zero
      map_mul' := fun x y => congrArg Multiplicative.ofAdd
        (l.map_add (Additive.ofMul x) (Additive.ofMul y)) }
  have hχ : Function.Surjective χ := by
    intro c
    obtain ⟨x, hx⟩ := (hs.comp (e κ).surjective) c.toAdd
    exact ⟨x.toMul, congrArg Multiplicative.ofAdd hx⟩
  have hf (σ : κ ≃ₐ[ResidueField R] κ) (x : B →ₐ[R] κ) :
      χ (toConv ((σ.restrictScalars R).toAlgHom.comp x)) = χ (toConv x) := by
    let a := (σ.restrictScalars R).toAlgHom
    have h : e κ (Additive.ofMul (toConv (a.comp x))) =
        torsionLevelMap (AlgPoints.map a) n (e κ (Additive.ofMul (toConv x))) :=
      Subtype.ext (he κ κ a (toConv x))
    exact congrArg Multiplicative.ofAdd ((congrArg s h).trans (hinv σ _))
  obtain ⟨q, hq, hg, hflat⟩ := HopfAlgebra.exists_finiteFlatConstantQuotient_of_invariant
    V χ hχ hf
  refine ⟨q, fun x => AlgHom.ext (hq x), fun x => ?_, hflat⟩
  rw [divisionSpectrum_reduction G hc n e he V x]
  exact hg x

end GoodReductionJacobian.RelativeGroupLaw
