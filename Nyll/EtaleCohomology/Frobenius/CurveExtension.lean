/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Frobenius.BlockAction
public import Nyll.EtaleCohomology.Frobenius.RationalBoundary
public import Nyll.EtaleCohomology.Frobenius.ConstantPart
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveFiniteLevelCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIFinalAssembly
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicShortExactWeights

/-!
# Constant subobjects and the boundary in degree one

On a curve the obstruction to injectivity on top compactly supported
cohomology is the image of the boundary out of degree one. The two
bounds below are on cohomology, so no assumption on the monodromy of
the middle term is used.
-/

public section

universe u

open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits
open Stacks.EtaleCohomology Representation
open Stacks.EtaleCohomology.LAdicSheaf

namespace EtaleCohomology

attribute [local instance] HasDerivedCategory.standard ModuleCat.hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable (B : BigEtaleSite.{u}) (X : B.Scheme) (ℓ : ℕ) [Fact ℓ.Prime] [IsNoetherian X.obj]
    [ConnectedSpace X.obj] {k : Type u} [Field k] [Fintype k] (f : X.obj ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]
    [IsAlgClosure k kbar] (p n : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ n)
    (hℓ : ℓ ≠ p) (ι : ℚ_[ℓ] →+* ℂ)
    {Γ A V C : Type*} [Group Γ] [AddCommGroup A] [Module ℚ_[ℓ] A] [FiniteDimensional ℚ_[ℓ] A]
    [AddCommGroup V] [Module ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V]
    [AddCommGroup C] [Module ℚ_[ℓ] C] [FiniteDimensional ℚ_[ℓ] C]
    {ρ : Representation ℚ_[ℓ] Γ A} {σ : Representation ℚ_[ℓ] Γ V}
    {τ : Representation ℚ_[ℓ] Γ C}

include hℓ in
/-- Separate the constant part from the geometric coinvariant kernel by
the strict gap between degree one and degree two. -/
theorem disjoint_of_curve_extension
    (i : IntertwiningMap ρ σ) (q : IntertwiningMap σ τ)
    (he : Function.Exact i q) (hq : Function.Surjective q)
    {F G H : LAdicSheaf.{u, u + 1} B X ℓ} (a : F ⟶ G) (b : G ⟶ H)
    (hw : ∀ n, LAdicSheaf.padicLevelMap a n ≫ LAdicSheaf.padicLevelMap b n = 0)
    (hs : ∀ n, (ShortComplex.mk _ _ (hw n)).ShortExact)
    (eA : LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F 2 ≃ₗ[ℚ_[ℓ]] A)
    (eV : LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar G 2 ≃ₗ[ℚ_[ℓ]]
      σ.Coinvariants)
    (eC : LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar H 2 ≃ₗ[ℚ_[ℓ]]
      τ.Coinvariants)
    (hF : ∀ v, (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar
      p n hcard F 2).hom v = ((p ^ n : ℕ) : ℚ_[ℓ]) • v)
    (hH : ∀ [FiniteDimensional ℚ_[ℓ]
          (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar H 1)],
      IsCharpolyNormMixedOfWeightLE (p ^ n) ι (0 + 1)
        (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar
          p n hcard H 1).hom) :
    Disjoint (LinearMap.range i.toLinearMap) (Coinvariants.ker σ) := by
  have : IsCurve k f := isCurve_of_smoothOfRelativeDimension_one_of_connectedSpace f
  have : IsAlgClosed kbar := IsAlgClosure.isAlgClosed k
  have hdim : topologicalKrullDim X.obj ≤ 1 := (IsCurve.topologicalKrullDim_eq_one (f := f)).le
  have hf :=
    finite_geometricCompactSupportPadicCohomology_padicLevel_of_topologicalKrullDim_le_one
      B X ℓ f j kbar hdim
  have hN : 1 < p ^ n := hcard ▸ Fintype.one_lt_card
  have hfd := LAdicSheaf.finiteDimensional_rationalGeometricCompactlySupportedCohomology
    B ℓ kbar p n hcard hℓ X f j
  have hF₂ : FiniteDimensional ℚ_[ℓ]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F 2) := hfd F 2
  have hG₂ : FiniteDimensional ℚ_[ℓ]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar G 2) := hfd G 2
  have hH₁ : FiniteDimensional ℚ_[ℓ]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar H 1) := hfd H 1
  have h₁ := exact_rationalBoundary_map B X ℓ f j kbar p n hcard a b hw hs 1 2 (by decide)
    (hf H 1)
  have h₂ := LAdicSheaf.exact_rationalGeometricCompactlySupportedCohomologyMap
    (f := f) (j := j) (kbar := kbar) a b hw hs 2 (hf F 2)
  have h₃ := surjective_two_rationalCohomologyMap B X ℓ f j kbar p n hcard a b hw hs (hf G 2)
  have hδ := rationalBoundary_frobenius B X ℓ f j kbar p n hcard a b hw hs 1 2 (by decide)
  refine @disjoint_coinvariants_ker_of_exact_weights ℚ_[ℓ] Γ _ _ A V C
    _ _ _ _ _ _ _ _ _ ρ σ τ i q he hq _ _ _ _ _ _ hH₁ _ _ hF₂ _ _ hG₂ _ _
    _ _ _ h₁ h₂ h₃ eA eV eC (p ^ n) hN ι 0 _ _ ?_ (@hH hH₁)
    (weight_two_of_scalar ι (p ^ n) _ hF)
  intro v
  exact congrArg (fun z => z.hom v) hδ

end EtaleCohomology
