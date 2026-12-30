/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.AdicKummerBoundary
public import Nyll.EtaleCohomology.Classical.AdicKummerCoordinates
public import Nyll.EtaleCohomology.Classical.EllPowerCoordinatesScalar
public import Nyll.EtaleCohomology.Classical.KummerCoordinatesPullback
import Nyll.EtaleCohomology.Classical.FiniteLevelScalars

/-!
# Specialization of the rational Kummer class

The constant class on the total space uses coordinates over a
coefficient ring. At a geometric point these specialize to compatible
roots, which can differ from the system chosen in the definition of
the field-valued Kummer boundary. A single nonzero adic scalar accounts
for this difference in every finite degree and after rationalization.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory
open EtaleCohomology.Classical EtaleFundamentalGroups.Cohomology
open scoped TensorProduct

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

namespace EtaleCohomology.KummerCoordinates

variable {X Y : Scheme.{u}} {R K : Type u} [CommRing R] [IsDomain R]
  [Field K] [IsAlgClosed K] {ℓ : ℕ} [Fact ℓ.Prime]

private theorem comparison_smul (p : X ⟶ Spec (.of K)) (hK : IsUnit (ℓ : K))
    (e : EllPowerCoordinates K ℓ) (a : ℤ_[ℓ]) (r : ℕ)
    (he : ∀ x : ellPowerCoefficients.{u} ℓ r,
      ellPowerRootsCoefficientEquiv K ℓ hK r x = e.equiv r (a.appr (r + 1) • x))
    (y : finiteLevelCohomology X ℓ r 2) :
    Sheaf.H.map (map p (e.equiv r)) 2 (a • y) =
      finiteLevelKummerCohomologyEquiv p ℓ hK r 2 y := by
  let C := constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}
  let A := ellPowerCoefficients.{u} ℓ r
  let ρ := a.appr (r + 1) • 𝟙 A
  have hρ : C.map ρ ≫ map p (e.equiv r) =
      (ellPowerConstantKummerKernelIso p ℓ hK r).hom := by
    apply ext
    intro V x
    rw [value_precomp, value_map]
    have h := ellPowerConstantKummerKernelIso_generator p ℓ hK r V x
    rw [he] at h
    exact h.symm
  have hs : Sheaf.H.map (C.map ρ) 2 y = a • y := by
    let F := C ⋙ Sheaf.functorH X.smallEtaleTopology 2
    rw [finiteLevel_smul_eq_appr_nsmul]
    change F.map (a.appr (r + 1) • 𝟙 A) y = a.appr (r + 1) • y
    rw [F.map_nsmul, F.map_id]
    rfl
  let H := Sheaf.functorH X.smallEtaleTopology 2
  have hm : H.map (C.map ρ) ≫ H.map (map p (e.equiv r)) =
      H.map (ellPowerConstantKummerKernelIso p ℓ hK r).hom :=
    (H.map_comp _ _).symm.trans (congrArg H.map hρ)
  exact (congrArg (Sheaf.H.map (map p (e.equiv r)) 2) hs.symm).trans
    (ConcreteCategory.congr_hom hm y)

variable (f : X ⟶ Y) (c : Y ⟶ Spec (.of R)) (p : X ⟶ Spec (.of K)) (φ : R →+* K)
  (h : f ≫ c = p ≫ Spec.map (CommRingCat.ofHom φ))
  (d : EllPowerCoordinates R ℓ) (hR : IsUnit (ℓ : R)) (hK : IsUnit (ℓ : K))

include h in
private theorem finite_specialization (a : ℤ_[ℓ]) (r : ℕ)
    (he : ∀ x : ellPowerCoefficients.{u} ℓ r,
      ellPowerRootsCoefficientEquiv K ℓ hK r x =
        (d.specialize φ hR).equiv r (a.appr (r + 1) • x))
    (z : Sheaf.H.{u} (etaleMultiplicativeGroupSheaf Y) 1) :
    finiteLevelCohomologyPullback ℓ f r 2 (finiteBoundary c d hR r z) =
      a • finiteKummerBoundary p ℓ hK r (etaleMultiplicativeGroupCohomologyPullback f 1 z) := by
  let e := d.specialize φ hR
  apply (cohomologyEquiv p e hK r).injective
  refine (pullback_cohomology f c p φ h (d.equiv r) (e.equiv r) (fun _ => rfl)
    2 (finiteBoundary c d hR r z)).trans ?_
  refine (congrArg (etaleRootsOfUnityCohomologyPullback f (ℓ ^ (r + 1)) 2)
    (finiteBoundary_eq c d hR r z)).trans ?_
  refine (etaleKummerBoundary_one_pullback f (pow_pos (Fact.out : ℓ.Prime).pos (r + 1))
    (by simpa only [Nat.cast_pow] using (unit_sections c hR).pow (r + 1)) z).trans ?_
  let z' := etaleMultiplicativeGroupCohomologyPullback f 1 z
  exact ((comparison_smul p hK e a r he (finiteKummerBoundary p ℓ hK r z')).trans
    (finiteKummerBoundary_kummer p ℓ hK r z')).symm

/-- One nonzero scalar works for every degree-one class and every
scheme over the geometric point. In particular it works simultaneously
for all components of its fibre. -/
theorem exists_specialization_scalar :
    ∃ a : ℚ_[ℓ], a ≠ 0 ∧ ∀ {T : Scheme.{u}} (j : T ⟶ Y) (q : T ⟶ Spec (.of K)),
      j ≫ c = q ≫ Spec.map (CommRingCat.ofHom φ) →
      ∀ z : Sheaf.H.{u} (etaleMultiplicativeGroupSheaf Y) 1,
        rationalEllAdicCohomologyPullback ℓ j 2 (rationalBoundary c d hR z) =
          a • rationalKummerBoundary q ℓ hK (etaleMultiplicativeGroupCohomologyPullback j 1 z) := by
  obtain ⟨a, ha, he⟩ :=
    (EllPowerCoordinates.ofField hK).exists_scalar (d.specialize φ hR)
  refine ⟨algebraMap ℤ_[ℓ] ℚ_[ℓ] a, PadicInt.coe_ne_zero.mpr ha, ?_⟩
  intro T j q w z
  let z' := etaleMultiplicativeGroupCohomologyPullback j 1 z
  have hi : ellAdicCohomologyPullback ℓ j 2 (integralBoundary c d hR z) =
      a • integralKummerBoundary q ℓ hK z' := by
    apply ellAdicCohomology_ext T ℓ 2
    exact fun r => finite_specialization j c q φ w d hR hK a r (he r) z
  change (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] ellAdicCohomologyPullback ℓ j 2 (integralBoundary c d hR z) =
    algebraMap ℤ_[ℓ] ℚ_[ℓ] a • ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] integralKummerBoundary q ℓ hK z')
  rw [hi, TensorProduct.tmul_smul, IsScalarTower.algebraMap_smul]

end EtaleCohomology.KummerCoordinates
