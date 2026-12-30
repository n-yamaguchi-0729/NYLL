/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Projective.HomogeneousChartSections

/-! # Evaluation of a homogeneous form on an arbitrary open -/

open AlgebraicGeometry.Scheme.Modules.GlueOfCocycle (rO rO_rO rO_bijective_of_le_le)

@[expose] public section

namespace AlgebraicGeometry.ProjSpace

open CategoryTheory HomogeneousChartSections

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Evaluation of homogeneous polynomials as sections of the twist. -/
noncomputable def homogeneousEvaluation
    {k : Type u} [CommRing k] {n : ℕ} {Z : Scheme.{u}}
    (φ : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) (d : ℕ)
    (U : Z.Opens) :
    ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d) →ₗ[k]
      twistObj (φ ≫ ProjSpace.π k n) φ d U where
  toFun p := ⟨fun i => rO inf_le_right (pullAway φ i (frac d p i)), by
    intro i j
    have h : (U ⊓ pullbackChart φ i) ⊓ pullbackChart φ j ≤ pullbackOverlap φ i j := by
      rw [pullbackOverlap_eq_inf]
      exact le_inf (inf_le_left.trans inf_le_right) inf_le_right
    have compat := congrArg (rO h) (restrictFun_pullAway_frac φ d p i j)
    simp only [map_mul, map_pow, rO_rO] at compat
    simpa only [rO_rO] using compat⟩
  map_add' p q := by
    apply twistObj.ext
    funext i
    change rO (inf_le_right : U ⊓ pullbackChart φ i ≤ pullbackChart φ i) (pullAway φ i (frac d (p +
      q) i)) =
      rO (inf_le_right : U ⊓ pullbackChart φ i ≤ pullbackChart φ i) (pullAway φ i (frac d p i)) +
        rO (inf_le_right : U ⊓ pullbackChart φ i ≤ pullbackChart φ i) (pullAway φ i (frac d q i))
    rw [frac_add, pullAway_add, map_add]
  map_smul' c p := by
    apply twistObj.ext
    funext i
    rw [RingHom.id_apply, twistObj.algebraMap_smul, twistObj.smul_val]
    change rO (inf_le_right : U ⊓ pullbackChart φ i ≤
      pullbackChart φ i) (pullAway φ i (frac d (c • p) i)) =
      _ * rO (inf_le_right : U ⊓ pullbackChart φ i ≤ pullbackChart φ i) (pullAway φ i (frac d p i))
    rw [frac_smul, pullAway_mul, map_mul, pullAway_algebraMap, restrictFun_algebraMap']

theorem exists_linearMap_homogeneousSubmodule_twistObj_top_val_eq
    {k : Type u} [CommRing k] {n : ℕ} {Z : Scheme.{u}}
    (φ : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) (d : ℕ) :
    ∃ θ : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d) →ₗ[k]
        ProjSpace.twistObj (φ ≫ ProjSpace.π k n) φ d ⊤,
      (∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d) (i : Fin (n + 1)),
        (θ ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩).val i =
          rO (inf_le_right : ⊤ ⊓ ProjSpace.pullbackChart φ i ≤
            ProjSpace.pullbackChart φ i)
            ((φ.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)
              (MvPolynomial.X i)))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)
                (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })))) ∧
      (∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
        θ ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩ = 0 ↔
          ∀ i : Fin (n + 1),
            (φ.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)
              (MvPolynomial.X i)))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)
                (MvPolynomial.X i)
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                      (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })) = 0) := by
  refine ⟨homogeneousEvaluation φ d ⊤, fun _ _ _ => rfl, fun F hF => ?_⟩
  let p : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k d) :=
    ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
  constructor
  · intro zero i
    apply (rO_bijective_of_le_le
      (inf_le_right : (⊤ : Z.Opens) ⊓ pullbackChart φ i ≤ pullbackChart φ i)
      (le_inf le_top le_rfl)).injective
    erw [map_zero]
    exact congrArg (fun g : twistObj (φ ≫ ProjSpace.π k n) φ d ⊤ => g.val i) zero
  · intro vanish
    apply twistObj.ext
    funext i
    change rO inf_le_right (pullAway φ i (frac d p i)) = 0
    have hi : pullAway φ i (frac d p i) = 0 := vanish i
    rw [hi, map_zero]

end AlgebraicGeometry.ProjSpace
