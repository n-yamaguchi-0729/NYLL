/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Duality.FiniteBilinear
public import Nyll.EtaleCohomology.Classical.AdicPullback
import Nyll.EtaleCohomology.Classical.FiniteTransport
import Nyll.EtaleCohomology.Duality.BoundaryTransport
import Nyll.EtaleCohomology.Duality.InverseImageSquare
import Nyll.EtaleCohomology.Duality.LevelOpen
import Nyll.EtaleCohomology.Duality.LevelPoincare
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomologyUnboundedExactness
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.TopCohomologyCountAlgClosed
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.ModuleOpenClosedTriangle

/-!
# Boundary tests for the original finite cohomology of an open subscheme

The finite pairing takes values in top cohomology of the proper ambient
space. Its left kernel is the image of restriction. Every endomorphism
preserving the open and the closed part respects the pairing. No
smoothness of the boundary is needed.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor
open Stacks.EtaleCohomology.LevelChange EtaleCohomology.Classical

namespace EtaleCohomology.Duality

attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : k)) {X Z : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [IsProper p] (m : ℕ) [SmoothOfRelativeDimension (m + 1) p]
    (U : X.Opens) (hu : (U : Set X).Nonempty)
    (i : Z ⟶ X) [IsClosedImmersion i] (hi : Set.range U.ι.base = (Set.range i.base)ᶜ)

include hℓ p hu hi

/-- The boundary obstruction in degree one less than the ambient dimension,
with a simultaneous naturality statement for all endomorphisms of the pair. -/
theorem exists_finite_boundary_pairing (r : ℕ) :
    ∃ P : finiteLevelCohomology U ℓ r m →ₗ[ℤ_[ℓ]]
        finiteLevelCohomology Z ℓ r (m + 1) →ₗ[ℤ_[ℓ]]
        finiteLevelCohomology X ℓ r (2 * (m + 1)),
      (∀ x, x ∈ LinearMap.range (finiteLevelCohomologyPullback ℓ U.ι r m) ↔
        ∀ y, P x y = 0) ∧
      ∀ (f : X ⟶ X) (g : U.toScheme ⟶ U.toScheme) (h : Z ⟶ Z),
        g ≫ U.ι = U.ι ≫ f → h ≫ i = i ≫ f → ∀ x y,
        P (finiteLevelCohomologyPullback ℓ g r m x)
          (finiteLevelCohomologyPullback ℓ h r (m + 1) y) =
          finiteLevelCohomologyPullback ℓ f r (2 * (m + 1)) (P x y) := by
  have : NeZero (ℓ ^ (r + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  let Λ := ZMod (ℓ ^ (r + 1))
  let O := unitAtLevel X ℓ r
  let a := etaleModuleExtensionByZeroAdj.{u, 0} Λ U.ι
  let b := etaleModuleInverseImageAdj.{u, 0} Λ i
  let L := etaleModuleExtensionByZero.{u, 0} Λ U.ι
  let R := etaleModuleRestriction.{u, 0} Λ U.ι
  have : PreservesFiniteLimits (etaleModuleDirectImage.{u, 0} Λ i) := by
    have := b.rightAdjoint_preservesLimits.{0, 0}
    infer_instance
  obtain ⟨_, hs⟩ := shortExact_etaleModuleExtensionByZero_directImage Λ i U.ι hi O
  have hm : m + 1 + 1 + m = 2 * (m + 1) := by omega
  obtain ⟨e, he⟩ := exists_finiteLevelYonedaEquiv_restriction U.ι ℓ r
  obtain ⟨d, -⟩ := exists_finiteLevelYonedaEquiv_pullback i ℓ r
  let A := finiteLevelCoordinates ℓ r e m
  let B := finiteLevelCoordinates ℓ r d (m + 1)
  let T := finiteLevelYonedaEquiv X ℓ r (2 * (m + 1))
  obtain ⟨P, hP⟩ := exists_finiteBilinear A B T (boundaryForm a b hs hm)
  refine ⟨P, ?_, ?_⟩
  · obtain ⟨t⟩ := nonempty_ext_unitSheaf_top_addEquiv_zmod_pow ℓ hℓ p (m + 1) r
    have hX := isDualityPerfect_of_smooth_proper hℓ p (m + 1) r t.toAddMonoidHom t.injective
    have hJ := isDualityPerfect_level_lisse_open hℓ p m U hu r t.toAddMonoidHom t.injective
      (unitAtLevel U ℓ r) (Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_constantSheaf _ _
        (by rw [ModuleCat.isFG_iff]; exact Module.Finite.of_finite))
    have hL := Ext.isDualityPerfect_of_iso (L.mapIso e).symm hJ
    have hz : ∀ z : Ext.{u + 1} (L.obj (R.obj O)) O m, ℓ ^ (r + 1) • z = 0 :=
      fun z => nsmul_eq_zero_of_nsmul_id (nsmul_id_unitSheaf (X := X) (N := ℓ ^ (r + 1))) z
    have hr (v) : A (finiteLevelCohomologyPullback ℓ U.ι r m v) =
        (finiteLevelYonedaEquiv X ℓ r m v).mapExactFunctor R := by
      change (selfExtCoordinates e m).symm (finiteLevelYonedaEquiv U ℓ r m _) = _
      rw [he m v, AddEquiv.symm_apply_apply]
    intro x
    have htest := exists_restriction_iff_boundaryForm_zero a b hs hm hL hX hz (A x)
    constructor
    · rintro ⟨v, rfl⟩ y
      apply T.injective
      rw [hP, map_zero]
      exact htest.mp ⟨_, (hr v).symm⟩ (B y)
    · intro hx
      obtain ⟨v, hv⟩ := htest.mpr (by
        intro z
        obtain ⟨y, rfl⟩ := B.surjective z
        rw [← hP, hx, map_zero])
      obtain ⟨w, rfl⟩ := (finiteLevelYonedaEquiv X ℓ r m).surjective v
      exact ⟨w, A.injective ((hr w).trans hv)⟩
  · intro f g h hg hh x y
    let F := etaleModuleInverseImage.{u, 0} Λ f
    let τ := restrictionSquare Λ U.ι f g hg
    let σ := inverseImageSquare Λ i f h hh
    obtain ⟨v, hv⟩ := exists_finiteLevelYonedaEquiv_pullback f ℓ r
    obtain ⟨_, hs'⟩ := shortExact_etaleModuleExtensionByZero_directImage Λ i U.ι hi
      (F.obj (L.obj (R.obj O)))
    have ht := transportsExt_boundaryForm a b hs hm τ σ v.hom hs'
      (transportsExt_finiteLevelCoordinates ℓ r e g m _ x)
      (transportsExt_finiteLevelCoordinates ℓ r d h (m + 1) _ y)
    apply T.injective
    rw [hP, show T (finiteLevelCohomologyPullback ℓ f r (2 * (m + 1)) (P x y)) =
      selfExtCoordinates v _ ((T (P x y)).mapExactFunctor F) from hv _ _, hP]
    exact ((transportsExt_iff_selfExtCoordinates v _ _).mp ht).symm

end EtaleCohomology.Duality
