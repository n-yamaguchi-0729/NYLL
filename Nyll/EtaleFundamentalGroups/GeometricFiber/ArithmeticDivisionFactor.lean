/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.FiniteFlatDivisionLabels

/-!
# The finite étale division factor over a Henselian base

Taking the kernel of the lifted constant quotient and then the quotient
of multiplication gives an actual finite étale factor. Its unit fibre is
labelled by the chosen finite group on both geometric fibres, using the
same map on the original multiplication kernel.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra WithConv ProCGroups IsLocalRing
open scoped FiniteGroupFunctions

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

variable {R : Type u} [CommRing R]

/-- The section of a constant finite scheme labelled by an additive element. -/
def constantDivisionSection (R T : Type u) [CommRing R] [CommRing T] [Algebra R T]
    {C : Type u} (c : C) :
    Spec (.of T) ⟶ Spec (.of (Multiplicative C → R)) :=
  Spec.algebraMap R T ≫ Spec.map (CommRingCat.ofHom
    (Pi.evalAlgHom R (fun _ : Multiplicative C => R) (Multiplicative.ofAdd c)).toRingHom)

variable [IsDomain R] [IsNoetherianRing R] [HenselianLocalRing R]
variable {J : Scheme.{u}} {f : J ⟶ Spec (.of R)} [IsSeparated f] [LocallyOfFiniteType f]
variable (G : RelativeGroupLaw R f) (hc : G.IsCommutative) (n : ℕ+)
variable [IsFinite (G.schemeNsmul n)] [Flat (G.schemeNsmul n)] [Surjective (G.schemeNsmul n)]
variable {Ω : Type u} [Field Ω] (V : ValuationSubring Ω)
variable [Algebra R Ω] [Algebra R V] [IsScalarTower R V Ω]
variable [Algebra R (ResidueField V)] [IsScalarTower R V (ResidueField V)]
variable [PerfectField (ResidueField R)] [Algebra (ResidueField R) (ResidueField V)]
variable [IsScalarTower R (ResidueField R) (ResidueField V)]
variable [IsSepClosed (ResidueField V)] [IsGalois (ResidueField R) (ResidueField V)]
variable {C : Type u} [AddCommGroup C] [Finite C]

local notation "κ" => ResidueField V
local notation "P₀" => Multiplicative C

/-- The prescribed finite quotient on the geometric special torsion gives
a finite étale multiplication factor with its original geometric labels on
both fibres. No properness of the ambient group is required. -/
theorem exists_arithmeticDivisionFactor (s : torsionLevel (G.AlgPoints hc κ) n →+ C)
    (hs : Function.Surjective s)
    (hinv : ∀ (σ : κ ≃ₐ[ResidueField R] κ) (x : torsionLevel (G.AlgPoints hc κ) n),
      s (torsionLevelMap (AlgPoints.map (σ.restrictScalars R).toAlgHom) n x) = s x) :
    let _ : IsFinite (G.schemeKerStr n) := MorphismProperty.of_isPullback (P := @IsFinite)
      (G.endKer_cartesian (G.nsmul f n idPoint)) (inferInstance : IsFinite (G.schemeNsmul n))
    ∃ (π : G.schemeKer n ⟶ Spec (.of (P₀ → R)))
      (D : G.ConstantMultiplicationFactor n (Spec.algebraMap R (P₀ → R)) π),
      (∀ x : torsionLevel (G.AlgPoints hc κ) n,
        ((G.torsionLevelEquivAlgSchemeKerPoints hc κ n x).val ≫ D.unitMap) ≫ D.unitIso.hom =
          constantDivisionSection R κ (s x)) ∧
      ∀ x : torsionLevel (G.AlgPoints hc Ω) n,
        ((G.torsionLevelEquivAlgSchemeKerPoints hc Ω n x).val ≫ D.unitMap) ≫ D.unitIso.hom =
          constantDivisionSection R Ω (s (torsionValuationReduction V G hc n x)) := by
  intro hker
  let : Fintype C := Fintype.ofFinite C
  have : Flat (G.schemeKerStr n) := MorphismProperty.of_isPullback (P := @Flat)
    (G.endKer_cartesian (G.nsmul f n idPoint)) (inferInstance : Flat (G.schemeNsmul n))
  obtain ⟨B, hB, hHopf, hfin, hflat, E, hE, e, he, hpoints, hhom⟩ :=
    exists_finiteFlatDivisionSpectrum G hc n P₀
  let : CommRing B := hB
  let : HopfAlgebra R B := hHopf
  have : Module.Finite R B := hfin
  have : Module.Flat R B := hflat
  obtain ⟨q, hs', hg', hf⟩ := exists_divisionSpectrum_quotient G hc n e he V s hs hinv
  let b := Spec.map (CommRingCat.ofHom q.toAlgHom.toRingHom)
  have : IsFinite b := hf.1
  have : Flat b := hf.2.1
  have : Surjective b := hf.2.2
  let π := G.schemeKerConstantMap n E hE q.toAlgHom
  have : IsFinite π.val := inferInstanceAs (IsFinite (E.hom ≫ b))
  have : Flat π.val := inferInstanceAs (Flat (E.hom ≫ b))
  have : Surjective π.val := inferInstanceAs (Surjective (E.hom ≫ b))
  have : IsLocallyNoetherian (Spec (.of (P₀ → R))) := inferInstance
  have : LocallyOfFinitePresentation π.val := inferInstance
  have : IsLocallyNoetherian J := LocallyOfFiniteType.isLocallyNoetherian f
  have : LocallyOfFinitePresentation (G.schemeNsmul n) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  obtain ⟨D⟩ := G.nonempty_constantMultiplicationFactor n hc
    (specHopfRelativeGroupLaw (R := R) (F := P₀ → R)) π (hhom q)
  refine ⟨π.val, D, ?_, ?_⟩
  · intro x
    obtain ⟨z, rfl⟩ := (e κ).surjective x
    exact ConstantMultiplicationFactor.point_eval_unitIso G n E hE q.toAlgHom
      D _ z.toMul.ofConv (hpoints κ z.toMul) _ (AlgHom.congr_fun (hs' z.toMul))
  · intro x
    obtain ⟨z, rfl⟩ := (e Ω).surjective x
    exact ConstantMultiplicationFactor.point_eval_unitIso G n E hE q.toAlgHom
      D _ z.toMul.ofConv (hpoints Ω z.toMul) _ (AlgHom.congr_fun (hg' z.toMul))

end GoodReductionJacobian.RelativeGroupLaw
