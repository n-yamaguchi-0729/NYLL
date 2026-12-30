/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModuleBaseChange
import Nyll.SchemeTheory.Morphisms.AppLECongr
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Tactic.FinCases
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.SchemeTheory.ProjectiveSpace.BaseChange
public import Nyll.SchemeTheory.ProjectiveSpace.Cover
public import Nyll.SchemeTheory.ProjectiveSpace.StandardChartsBaseChange
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjTwistDatum
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap

/-!
# Coordinate sections under coefficient base change

These maps retain the actual homogeneous localization, coordinate ratios and
pullback charts. Section naturality uses a specified commutative square and two
open containments, without a flatness, field or affine-morphism hypothesis.
-/

open Stacks.AlgebraicGeometry.ProjPolyChart (coeffGradedHom)

open AlgebraicGeometry.Scheme.Modules.GlueOfCocycle (rO)

open Stacks.AlgebraicGeometry.ProjPolyChart (X_mem_one irrelevant_le_map_coeffGradedHom)

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry.ProjSpace.ChartSectionsBaseChange

open AlgebraicCurves.Geometry.Projective.Proofs.ProjSpace_isPullback_map.AlgebraicGeometry.ProjSpace
  (awayMapX_ratio awayMapX_eq_awayMap)

open Stacks.AlgebraicGeometry.ProjPolyChart (chartBaseChange chartBaseChange_mk)

variable {A : Type u} [CommRing A] {n : ℕ} {Z : Scheme.{u}}
  (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsAffineHom ι]
  (B : Type u) [CommRing B] [Algebra A B] {Z' : Scheme.{u}}
  (ι' : Z' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) B)) [IsAffineHom ι']
  (e : Z' ⟶ Z)

local notation "𝒜A" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A
local notation "𝒜B" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) B

omit [IsAffineHom ι] [IsAffineHom ι'] in
/-- Coefficient base change preserves the actual pulled-back coordinate chart. -/
theorem preimage_pullbackChart (hcomp : e ≫ ι = ι' ≫ ProjSpace.map A B n) (j : Fin (n + 1)) :
    e ⁻¹ᵁ ProjSpace.pullbackChart ι j = ProjSpace.pullbackChart ι' j := by
  rw [ProjSpace.pullbackChart_eq, ProjSpace.pullbackChart_eq, ← Scheme.Hom.comp_preimage, hcomp,
    Scheme.Hom.comp_preimage, ProjSpace.map_preimage_basicOpen_X]

/-- Coefficient base change preserves intersections in the standard affine covers. -/
theorem preimage_inter (hcomp : e ≫ ι = ι' ≫ ProjSpace.map A B n) {i : ℕ} (s :
  (ProjSpace.stdCoverPullback ι).Idx i) :
    e ⁻¹ᵁ (ProjSpace.stdCoverPullback ι).inter s = (ProjSpace.stdCoverPullback ι').inter s := by
  change {t : Fin (i + 1) → ULift.{u} (Fin (n + 1)) // StrictMono t} at s
  change e ⁻¹ᵁ (⨅ j, ProjSpace.pullbackChart ι (s.val j).down) =
    ⨅ j, ProjSpace.pullbackChart ι' (s.val j).down
  rw [Stacks.Cech.preimage_iInf]
  exact congrArg (fun F : Fin (i + 1) → Z'.Opens => ⨅ j, F j)
    (funext fun j => preimage_pullbackChart ι B ι' e hcomp (s.val j).down)

/-- Transport the chart square along the equality of the two coordinate polynomials. -/
private theorem chartSquare (i : Fin (n + 1)) :
    Proj.awayToSection 𝒜A (X i) ≫
      (ProjSpace.map A B n).appLE (Proj.basicOpen 𝒜A (X i)) (Proj.basicOpen 𝒜B (X i))
        (ProjSpace.map_preimage_basicOpen_X A B n i).ge =
      CommRingCat.ofHom (chartBaseChange A n (algebraMap A B) i) ≫ Proj.awayToSection 𝒜B (X i) := by
  let f := coeffGradedHom A n (algebraMap A B)
  have aux (y : MvPolynomial (Fin (n + 1)) B) (h : f (X i) = y) :
      Proj.awayToSection 𝒜A (X i) ≫
        (ProjSpace.map A B n).appLE (Proj.basicOpen 𝒜A (X i))
          (Proj.basicOpen 𝒜B y) (by subst y; exact le_rfl) =
        CommRingCat.ofHom (h ▸ (Away.map f (X i) :
          Away 𝒜A (X i) →+* Away 𝒜B (f (X i)))) ≫ Proj.awayToSection 𝒜B y := by
    subst y
    exact Proj.awayToSection_comp_appLE f
      (irrelevant_le_map_coeffGradedHom A n (algebraMap A B)) (X_mem_one A n i)
  rw [awayMapX_eq_awayMap]
  exact aux (X i) (MvPolynomial.map_X (algebraMap A B) i)

omit [IsAffineHom ι] [IsAffineHom ι'] in
/-- The actual chart-section map commutes with a given coefficient square. -/
theorem restrictFun_app_pullAway (hcomp : e ≫ ι = ι' ≫ ProjSpace.map A B n) (i : Fin (n + 1))
    (a : Away 𝒜A (MvPolynomial.X i)) {W' : Z'.Opens}
    (h₁ : W' ≤ e ⁻¹ᵁ ProjSpace.pullbackChart ι i) (h₂ : W' ≤ ProjSpace.pullbackChart ι' i) :
    rO h₁ ((e.app (ProjSpace.pullbackChart ι i)).hom
        ((ι.app (Proj.basicOpen 𝒜A (MvPolynomial.X i))).hom ((Proj.awayToSection 𝒜A (MvPolynomial.X
          i)).hom a)))
      = rO h₂ ((ι'.app (Proj.basicOpen 𝒜B (MvPolynomial.X i))).hom
          ((Proj.awayToSection 𝒜B (MvPolynomial.X i)).hom (chartBaseChange A n
            (algebraMap A B) i a))) := by
  let U := Proj.basicOpen 𝒜A (X i)
  let V := Proj.basicOpen 𝒜B (X i)
  let W := ProjSpace.pullbackChart ι i
  let g := ProjSpace.map A B n
  have hv : V ≤ g ⁻¹ᵁ U := (ProjSpace.map_preimage_basicOpen_X A B n i).ge
  have square : ι.appLE U W le_rfl ≫ e.appLE W W' h₁ =
      g.appLE U V hv ≫ ι'.appLE V W' h₂ :=
    (Scheme.Hom.appLE_comp_appLE e ι U W W' le_rfl h₁).trans
      ((Scheme.Hom.appLE_congr_hom hcomp U W' _ _).trans
        (Scheme.Hom.appLE_comp_appLE ι' g U V W' hv h₂).symm)
  have total : Proj.awayToSection 𝒜A (X i) ≫ ι.app U ≫ e.appLE W W' h₁ =
      CommRingCat.ofHom (chartBaseChange A n (algebraMap A B) i) ≫ Proj.awayToSection 𝒜B (X i) ≫
        ι'.appLE V W' h₂ := by
    erw [← Scheme.Hom.appLE_eq_app, square, ← Category.assoc, chartSquare, Category.assoc]
  exact congrArg (fun f : CommRingCat.of (Away 𝒜A (X i)) ⟶ Γ(Z', W') => f.hom a) total

omit [IsAffineHom ι] [IsAffineHom ι'] in
/-- The chart-section square preserves the original transition units. -/
theorem restrictFun_app_frameUnit (hcomp : e ≫ ι = ι' ≫ ProjSpace.map A B n) (i j : Fin (n + 1))
  {W' : Z'.Opens}
    (h₁ : W' ≤ e ⁻¹ᵁ ProjSpace.pullbackChart ι i) (h₂ : W' ≤ ProjSpace.pullbackChart ι' i) :
    rO h₁ ((e.app (ProjSpace.pullbackChart ι i)).hom (ProjSpace.frameUnit ι i j))
      = rO h₂ (ProjSpace.frameUnit ι' i j) := by
  rw [ProjSpace.frameUnit, ProjSpace.frameUnit, restrictFun_app_pullAway ι B ι' e hcomp i _ h₁ h₂,
    awayMapX_ratio]

/-- Pulling back sections commutes with the two specified restrictions. -/
theorem restrictFun_app_eq {U V : Z.Opens} (hVU : V ≤ U) {W' : Z'.Opens} (h₁ : W' ≤ e ⁻¹ᵁ V) (h₂ :
  W' ≤ e ⁻¹ᵁ U)
    (x : Γ(Z, U)) :
    rO h₁ ((e.app V).hom (rO hVU x)) = rO
      h₂ ((e.app U).hom x) := by
  exact congrArg (fun f : Γ(Z, U) ⟶ Γ(Z', W') => f.hom x)
    (e.map_appLE h₁ (homOfLE hVU).op)

/-- The numerator formula expressed using an IsHomogeneous proof. -/
theorem toB_mkDeg (i : Fin (n + 1)) (d : ℕ) (F : MvPolynomial (Fin (n + 1)) A) (hF :
  F.IsHomogeneous d) :
    chartBaseChange A n (algebraMap A B) i (HomogeneousLocalization.mk
        { deg := d
          num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
          den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
            (MvPolynomial.isHomogeneous_X_pow i d)⟩
          den_mem := ⟨d, rfl⟩ } : Away 𝒜A (MvPolynomial.X i)) =
      (HomogeneousLocalization.mk
        { deg := d
          num := ⟨MvPolynomial.map (algebraMap A B) F,
            (MvPolynomial.mem_homogeneousSubmodule d _).mpr (hF.map (algebraMap A B))⟩
          den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
            (MvPolynomial.isHomogeneous_X_pow i d)⟩
          den_mem := ⟨d, rfl⟩ } : Away 𝒜B (MvPolynomial.X i)) := by
  have hp : F ∈ 𝒜A (d • 1) := by
    simpa only [nsmul_eq_mul, Nat.cast_id, mul_one] using
      (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF
  refine Eq.trans ?_ ((chartBaseChange_mk A n (algebraMap A B) i d F hp
    ((coeffGradedHom A n (algebraMap A B)).map_mem hp)).trans ?_)
  · apply congrArg (chartBaseChange A n (algebraMap A B) i)
    ext
    rfl
  · ext
    rfl

end AlgebraicGeometry.ProjSpace.ChartSectionsBaseChange
