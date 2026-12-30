/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Reduction.FiniteFlatTorsionReduction
public import Nyll.AbelianVarieties.Geometry.Torsion.Degree
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.TowerPointComparison

/-!
# Torsion and reduction over an extended valuation base

Identify torsion points after extending the base ring by projection to
the original group. This identification respects scalar actions and
valuation reduction through finite multiplication kernels.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory ProCGroups

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
variable {J : Scheme.{u}} {f : J ⟶ Spec (.of R)}
variable (G : RelativeGroupLaw R f) (hc : G.IsCommutative) (m : ℕ+)

local notation "ι" => Spec.algebraMap R S
local notation "H" => G.baseChange ι
local notation "hcS" => IsCommutative.baseChange ι hc

/-- Finiteness, flatness and surjectivity of the actual multiplication
map persist after extending the base ring. -/
theorem finite_flat_surjective_schemeNsmul_baseChange
    (h : IsFinite (G.schemeNsmul m) ∧ Flat (G.schemeNsmul m) ∧ Surjective (G.schemeNsmul m)) :
    IsFinite ((H).schemeNsmul m) ∧ Flat ((H).schemeNsmul m) ∧ Surjective ((H).schemeNsmul m) := by
  have sq := (G.isPullback_baseChange_schemeNsmul ι m).flip
  exact ⟨MorphismProperty.of_isPullback (P := @IsFinite) sq h.1,
    MorphismProperty.of_isPullback (P := @Flat) sq h.2.1,
    MorphismProperty.of_isPullback (P := @Surjective) sq h.2.2⟩

/-- Torsion on the base change and on the original group over the same
coefficient algebra, via the original pullback projection. -/
def torsionTowerEquiv (T : Type u) [CommRing T] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] :
    torsionLevel ((H).AlgPoints hcS T) m ≃+ torsionLevel (G.AlgPoints hc T) m := by
  let e := G.algPointsBaseChangeEquivOfTower (S := S) (T := T) hc
  exact
    { toFun := torsionLevelMap e.toAddMonoidHom m
      invFun := torsionLevelMap e.symm.toAddMonoidHom m
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (e.apply_symm_apply x.val)
      map_add' := (torsionLevelMap e.toAddMonoidHom m).map_add }

/-- Naturality of the point identification for a change of coefficients. -/
theorem torsionTowerEquiv_map {T T' : Type u} [CommRing T] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] [CommRing T'] [Algebra R T'] [Algebra S T'] [IsScalarTower R S T']
    (a : T →ₐ[S] T') (x : torsionLevel ((H).AlgPoints hcS T) m) :
    torsionTowerEquiv S G hc m T' (torsionLevelMap (AlgPoints.map a) m x) =
      torsionLevelMap (AlgPoints.map (a.restrictScalars R)) m (torsionTowerEquiv S G hc m T x) :=
  Subtype.ext (G.algPointsBaseChangeEquivOfTower_map hc a x.val)

variable {Ω : Type u} [Field Ω] (V : ValuationSubring Ω)
variable [Algebra R Ω] [Algebra S Ω] [IsScalarTower R S Ω]
variable [Algebra R V] [Algebra S V] [IsScalarTower R S V] [IsScalarTower R V Ω]
variable [IsScalarTower S V Ω]
variable [Algebra R (IsLocalRing.ResidueField V)] [Algebra S (IsLocalRing.ResidueField V)]
variable [IsScalarTower R S (IsLocalRing.ResidueField V)]
variable [IsScalarTower R V (IsLocalRing.ResidueField V)]
variable [IsScalarTower S V (IsLocalRing.ResidueField V)]

local notation "κ" => IsLocalRing.ResidueField V

/-- The two actual geometric torsion maps agree by applying the same
integral representative before and after the change of the base. -/
theorem torsionTowerEquiv_reduction [IsFinite (G.schemeKerStr m)]
    [IsFinite ((H).schemeKerStr m)] (x : torsionLevel ((H).AlgPoints hcS Ω) m) :
    torsionTowerEquiv S G hc m κ (torsionValuationReduction V H hcS m x) =
      torsionValuationReduction V G hc m (torsionTowerEquiv S G hc m Ω x) := by
  obtain ⟨z, rfl⟩ := (torsionLevelMap_valuation_bijective V H hcS m).surjective x
  rw [torsionValuationReduction_map, torsionTowerEquiv_map, torsionTowerEquiv_map]
  let y := torsionTowerEquiv S G hc m (↥V) z
  exact (torsionValuationReduction_map V G hc m y).symm

end GoodReductionJacobian.RelativeGroupLaw
