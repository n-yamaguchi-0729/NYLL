/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RestrictedRayBaseChange
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.GenericSourceRayTransport
public import Nyll.EtaleFundamentalGroups.GaloisCovers.NativeArtinCoverTransfer

/-!
# Original native ray transfer at a supplied generic point

The actual closure comparison transports the original generic ray map to
the supplied ambient field. On every original native absolute-abelian
representative the transported map is the literal ray projection. The map
is independent of the chosen closure comparison.

For an actual finite cover, the proved native transfer theorem then gives
the exact ray-transfer square. The finite coefficient fields of the two
curve models may differ from the coefficient field used by CFT. The only
reindexing data are equalities of the original ray subgroups, so changing
finite constants never changes an original absolute-abelian representative.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve FunctionField FunctionField.RayClass LocalClassFieldTheory
open ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients

namespace EtaleFundamentalGroups.Tame

section SuppliedRayMap

variable {k F Ω : Type u} [Field k] [Finite k] [Field F] [Field Ω]
  [Algebra k F] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [FunctionField k F] [HasPrincipalDivisors k F]
  [Algebra F Ω] [IsSepClosure F Ω] [IsSepClosed Ω]
  {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U] [IsNormalIntegral U]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (j : U ⟶ X) [IsOpenImmersion j]
  (p : Spec (.of F) ⟶ U) [IsDominant p] [IsPreimmersion p]
  (hp : p ≫ (j ≫ c) = Spec.map (CommRingCat.ofHom (algebraMap k F)))
  (eΩ : SeparableClosure F ≃ₐ[F] Ω)

local notation "m" => Inertia.genericSourceBoundaryModulus c j p hp

/-- The original native ray map at the actual supplied generic point. -/
def suppliedGenericBoundaryRayAbelianHom :
    TopologicalAbelianization π₁ᵉᵗ(ξ F Ω ≫ p) →ₜ*
      (localAbsoluteAbelianProfinite F ⧸ artinRaySubgroup m) :=
  (genericBoundaryRayAbelianHom c j p hp).comp
    (ContinuousMonoidHom.ofClass
      (TopologicalAbelianization.congr (fieldSourceClosureGroupEquiv p eΩ)).symm)

/-- Transport of the actual native source map leaves its original ray
representative unchanged. -/
theorem suppliedGenericBoundaryRayAbelianHom_nativeSource
    (a : localAbsoluteAbelianProfinite F) :
    suppliedGenericBoundaryRayAbelianHom c j p hp eΩ
        (nativeSourceAbelianHomOfClosure p eΩ a) =
      QuotientGroup.mk' (artinRaySubgroup m) a := by
  obtain ⟨σ, rfl⟩ := TopologicalAbelianization.surjective_mk Gal(SeparableClosure F/F) a
  have hcomparison := nativeSourceAbelianHomOfClosure_comparison p eΩ
    (TopologicalAbelianization.mk Gal(SeparableClosure F/F) σ)
  have hcancel :=
    (TopologicalAbelianization.congr (fieldSourceClosureGroupEquiv p eΩ)).symm_apply_apply
      (TopologicalAbelianization.map
        (fieldSourceAbsoluteGaloisHom F (SeparableClosure F) p)
        (TopologicalAbelianization.mk Gal(SeparableClosure F/F) σ))
  have hrepresentative :=
    (congrArg (genericBoundaryRayAbelianHom c j p hp)
      (TopologicalAbelianization.map_apply_mk
        (fieldSourceAbsoluteGaloisHom F (SeparableClosure F) p) σ)).trans
      ((genericBoundaryRayAbelianHom_mk c j p hp
        (fieldSourceAbsoluteGaloisHom F (SeparableClosure F) p σ)).trans
        (genericBoundaryRayHom_fieldSource c j p hp σ))
  exact (congrArg (suppliedGenericBoundaryRayAbelianHom c j p hp eΩ) hcomparison).trans
    ((congrArg (genericBoundaryRayAbelianHom c j p hp) hcancel).trans hrepresentative)

/-- Every original ray class comes from an original supplied-fiber
abelian class. -/
theorem suppliedGenericBoundaryRayAbelianHom_surjective :
    Function.Surjective (suppliedGenericBoundaryRayAbelianHom c j p hp eΩ) := by
  intro g
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (artinRaySubgroup m) g
  exact ⟨nativeSourceAbelianHomOfClosure p eΩ a,
    suppliedGenericBoundaryRayAbelianHom_nativeSource c j p hp eΩ a⟩

/-- The supplied-point ray map is independent of the actual closure
comparison, since its values on the surjective native source map agree. -/
theorem suppliedGenericBoundaryRayAbelianHom_eq
    (eΩ' : SeparableClosure F ≃ₐ[F] Ω) :
    suppliedGenericBoundaryRayAbelianHom c j p hp eΩ =
      suppliedGenericBoundaryRayAbelianHom c j p hp eΩ' := by
  apply ContinuousMonoidHom.ext
  intro b
  obtain ⟨a, rfl⟩ := nativeSourceAbelianHomOfClosure_surjective p eΩ b
  calc
    suppliedGenericBoundaryRayAbelianHom c j p hp eΩ
        (nativeSourceAbelianHomOfClosure p eΩ a) =
        QuotientGroup.mk' (artinRaySubgroup m) a :=
      suppliedGenericBoundaryRayAbelianHom_nativeSource c j p hp eΩ a
    _ = suppliedGenericBoundaryRayAbelianHom c j p hp eΩ'
        (nativeSourceAbelianHomOfClosure p eΩ' a) :=
      (suppliedGenericBoundaryRayAbelianHom_nativeSource c j p hp eΩ' a).symm
    _ = suppliedGenericBoundaryRayAbelianHom c j p hp eΩ'
        (nativeSourceAbelianHomOfClosure p eΩ a) :=
      congrArg (suppliedGenericBoundaryRayAbelianHom c j p hp eΩ')
        (DFunLike.congr_fun (nativeSourceAbelianHomOfClosure_eq p eΩ' eΩ) a)

end SuppliedRayMap

section CoverTransfer

variable {k₁ k₂ K L Ω : Type u}
  [Field k₁] [Finite k₁] [Field k₂] [Finite k₂]
  [Field K] [Field L] [Field Ω]
  [Algebra k₁ K] [Algebra (RatFunc k₁) K] [IsScalarTower k₁ (RatFunc k₁) K]
  [FunctionField k₁ K] [HasPrincipalDivisors k₁ K]
  [Algebra k₂ L] [Algebra (RatFunc k₂) L] [IsScalarTower k₂ (RatFunc k₂) L]
  [FunctionField k₂ L] [HasPrincipalDivisors k₂ L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
  [IsSepClosure K Ω] [IsSepClosure L Ω] [IsSepClosed Ω]
  {X₁ U X₂ : Scheme.{u}} [IsIntegral X₁] [IsIntegral U] [IsNormalIntegral U]
  [IsIntegral X₂]
  (c₁ : X₁ ⟶ Spec (.of k₁)) [SmoothOfRelativeDimension 1 c₁] [IsProper c₁]
  (j₁ : U ⟶ X₁) [IsOpenImmersion j₁]
  (p : Spec (.of K) ⟶ U) [IsDominant p] [IsPreimmersion p]
  (hp : p ≫ (j₁ ≫ c₁) = Spec.map (CommRingCat.ofHom (algebraMap k₁ K)))
  (eK : SeparableClosure K ≃ₐ[K] Ω)
  (W : FiniteEtale U) [IsIntegral W.left] [IsNormalIntegral W.left]
  (c₂ : X₂ ⟶ Spec (.of k₂)) [SmoothOfRelativeDimension 1 c₂] [IsProper c₂]
  (j₂ : W.left ⟶ X₂) [IsOpenImmersion j₂]
  (q : Spec (.of L) ⟶ W.left) [IsDominant q] [IsPreimmersion q]
  (hq : q ≫ (j₂ ≫ c₂) = Spec.map (CommRingCat.ofHom (algebraMap k₂ L)))
  (eL : SeparableClosure L ≃ₐ[L] Ω)
  (hpoint : (ξ L Ω ≫ q) ≫ W.hom = ξ K Ω ≫ p)
  (M : OpenNormalSubgroup π₁ᵉᵗ(ξ K Ω ≫ p))
  (eW : π₁ᵉᵗ(ξ L Ω ≫ q) ≃ₜ* M.toSubgroup)
  (heW : ∀ g : π₁ᵉᵗ(ξ L Ω ≫ q),
    (eW g).val = pointedFundamentalGroupHom W.hom
      (ξ L Ω ≫ q) (ξ K Ω ≫ p) hpoint g)

variable (k : Type v) [Field k] [Finite k]
  [Algebra k K] [Algebra k L] [IsScalarTower k K L]
  [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
  [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L] [FunctionField k L]
  [HasPrincipalDivisors k K] [HasPrincipalDivisors k L]
  (m : FunctionField.RayClass.Modulus k K) (hm : ∀ v, m v ≤ 1)
  (hsub₁ : artinRaySubgroup (Inertia.genericSourceBoundaryModulus c₁ j₁ p hp) =
    artinRaySubgroup m)
  (hsub₂ : artinRaySubgroup (Inertia.genericSourceBoundaryModulus c₂ j₂ q hq) =
    artinRaySubgroup (reindexAlongPlaces L m))

include heW in
/-- Original native ray transfer equals original covering-group transfer
after the actual boundary subgroups are identified. This is proved on
all original abelian representatives, before any reciprocity density
argument. The arithmetic curve bases and the CFT coefficient field may differ. -/
theorem suppliedGenericBoundaryRayAbelianHom_transfer
    (a : TopologicalAbelianization π₁ᵉᵗ(ξ K Ω ≫ p)) :
    have _ : Finite (π₁ᵉᵗ(ξ K Ω ≫ p) ⧸ M.toSubgroup) :=
      Subgroup.quotient_finite_of_isOpen M.toSubgroup M.isOpen'
    QuotientGroup.quotientMulEquivOfEq hsub₂
        (suppliedGenericBoundaryRayAbelianHom c₂ j₂ q hq eL
          ((TopologicalAbelianization.congr eW).symm
            (openNormalTransferTopologicalAbelianization M a))) =
      nativeRayTransferOfEmbedding K L (coverSourceNativeEmbedding K L Ω eK) k m hm
        (QuotientGroup.quotientMulEquivOfEq hsub₁
          (suppliedGenericBoundaryRayAbelianHom c₁ j₁ p hp eK a)) := by
  intro hMfinite
  obtain ⟨b, rfl⟩ := nativeSourceAbelianHomOfClosure_surjective p eK a
  have hcover := nativeAbsoluteTransfer_coverSource K L Ω eK W p q hpoint M eW heW eL b
  have hupper :=
    (congrArg (QuotientGroup.quotientMulEquivOfEq hsub₂)
      (suppliedGenericBoundaryRayAbelianHom_nativeSource c₂ j₂ q hq eL
        (nativeAbsoluteTransferOfEmbedding K L
          (coverSourceNativeEmbedding K L Ω eK) b))).trans
      (QuotientGroup.quotientMulEquivOfEq_mk hsub₂
        (nativeAbsoluteTransferOfEmbedding K L
          (coverSourceNativeEmbedding K L Ω eK) b))
  have hlower :=
    (congrArg (QuotientGroup.quotientMulEquivOfEq hsub₁)
      (suppliedGenericBoundaryRayAbelianHom_nativeSource c₁ j₁ p hp eK b)).trans
      (QuotientGroup.quotientMulEquivOfEq_mk hsub₁ b)
  have hcoverImage := congrArg
    (fun t => QuotientGroup.quotientMulEquivOfEq hsub₂
      (suppliedGenericBoundaryRayAbelianHom c₂ j₂ q hq eL t)) hcover.symm
  exact hcoverImage.trans
    (hupper.trans
      ((nativeRayTransferOfEmbedding_mk K L
        (coverSourceNativeEmbedding K L Ω eK) k m hm b).symm.trans
        (congrArg (nativeRayTransferOfEmbedding K L
          (coverSourceNativeEmbedding K L Ω eK) k m hm) hlower.symm)))

end CoverTransfer

end EtaleFundamentalGroups.Tame
