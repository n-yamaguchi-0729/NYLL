/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.FiniteType.FiniteTypePullback
public import Nyll.SchemeTheory.Modules.Functoriality.ClosedImmersionCounit
public import Nyll.SchemeTheory.Modules.Quasicoherent.QuasicoherentPullback
public import Nyll.SchemeTheory.ProjectiveSpace.AdicFreeTwistCokernel
public import Nyll.SchemeTheory.ProjectiveSpace.ClosedImmersionBaseChange
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Returning reconstructed ambient cokernels to a closed projective family

Pulling the actual reconstructed cokernel back to the closed family gives
a quasicoherent finite-type module there. At every original adic level,
the constructed comparison identifies its pullback with the cokernel of
the original presenting morphism pulled back to that same closed level.
No assertion that the ambient cokernel is supported on the closed family
is needed for this construction.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory

namespace AlgebraicGeometry.ProjSpace

open Scheme.Modules

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
  (n : ℕ) {Y : Scheme.{u}}
  (j : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))

/-- The actual coefficient pullback and the actual closed-family
pullback agree through the constructed base-change embedding. -/
def closedImmersionModulePullbackBaseChangeIso
    (M : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).Modules) :
    (Scheme.Modules.pullback
      (Limits.pullback.fst (j ≫ π R n)
        (Spec.map (CommRingCat.ofHom (algebraMap R A))))).obj
      ((Scheme.Modules.pullback j).obj M) ≅
    (Scheme.Modules.pullback (closedImmersionBaseChangeMap R A n j)).obj
      ((Scheme.Modules.pullback (map R A n)).obj M) :=
  (pullbackComp
      (Limits.pullback.fst (j ≫ π R n)
        (Spec.map (CommRingCat.ofHom (algebraMap R A)))) j).app M ≪≫
    (pullbackCongr (closedImmersionBaseChangeMap_comp_map R A n j).symm).app M ≪≫
      ((pullbackComp (closedImmersionBaseChangeMap R A n j) (map R A n)).app M).symm

/-- Pulling back a genuine ambient comparison with a closed direct image
recovers the original module through the original closed-immersion counit. -/
def closedImmersionModuleFromAmbientIso [IsClosedImmersion j]
    (M : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).Modules)
    (C : (Limits.pullback (j ≫ π R n)
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))).Modules)
    [C.IsQuasicoherent]
    (e : (Scheme.Modules.pullback (map R A n)).obj M ≅
      (pushforward (closedImmersionBaseChangeMap R A n j)).obj C) :
    (Scheme.Modules.pullback
      (Limits.pullback.fst (j ≫ π R n)
        (Spec.map (CommRingCat.ofHom (algebraMap R A))))).obj
      ((Scheme.Modules.pullback j).obj M) ≅ C := by
  have : IsIso
      ((pullbackPushforwardAdjunction (closedImmersionBaseChangeMap R A n j)).counit.app C) :=
    isIso_pullbackCounit_of_isClosedImmersion (closedImmersionBaseChangeMap R A n j) C
  exact closedImmersionModulePullbackBaseChangeIso R A n j M ≪≫
    (Scheme.Modules.pullback (closedImmersionBaseChangeMap R A n j)).mapIso e ≪≫
      asIso ((pullbackPushforwardAdjunction
        (closedImmersionBaseChangeMap R A n j)).counit.app C)

variable (J K : Type u) [Finite K] (d : ℕ)

/-- Recovery of a presentation after restriction to the closed family. -/
structure ClosedTwistComparison (φ : FreeTwistHom R n J K d)
    (ψ : FreeTwistHom A n J K d) : Prop where
  /-- The base change on the family is the cokernel of the restricted map. -/
  iso : Nonempty ((Scheme.Modules.pullback
    (Limits.pullback.fst (j ≫ π R n) (Spec.map (CommRingCat.ofHom (algebraMap R A))))).obj
      ((Scheme.Modules.pullback j).obj (cokernel φ)) ≅
    cokernel ((Scheme.Modules.pullback (closedImmersionBaseChangeMap R A n j)).map ψ))

private theorem restrictTwistComparison (φ : FreeTwistHom R n J K d)
    (ψ : FreeTwistHom A n J K d) (h : TwistComparison R A n J K d φ ψ) :
    ClosedTwistComparison R A n j J K d φ ψ := by
  obtain ⟨e, _⟩ := h.out
  exact ⟨⟨closedImmersionModulePullbackBaseChangeIso R A n j (cokernel φ) ≪≫
    (Scheme.Modules.pullback (closedImmersionBaseChangeMap R A n j)).mapIso e ≪≫
    PreservesCokernel.iso (Scheme.Modules.pullback (closedImmersionBaseChangeMap R A n j)) ψ⟩⟩

omit A [CommRing A] [Algebra R A]

/-- Restriction of any free twist presentation is quasicoherent and of finite type. -/
theorem closedImmersionFreeTwistCokernel_properties (φ : FreeTwistHom R n J K d) :
    ((Scheme.Modules.pullback j).obj (cokernel φ)).IsQuasicoherent ∧
    ((Scheme.Modules.pullback j).obj (cokernel φ)).IsFiniteType := by
  have : (cokernel φ).IsQuasicoherent := freeTwistCokernel_quasicoherent R n J K d φ
  have : (cokernel φ).IsFiniteType := freeTwistCokernel_finiteType R n J K d φ
  exact ⟨isQuasicoherent_pullback j _, isFiniteType_pullback j _⟩

private theorem restrictStages (a : Ideal R)
    (H : ∀ (B : Type u) [CommRing B], Type u)
    (T : ∀ (B C : Type u) [CommRing B] [CommRing C], (B →+* C) → H B → H C)
    (P Q : ∀ (B : Type u) [CommRing B] [Algebra R B], H R → H B → Prop)
    (h : ∀ (B : Type u) [CommRing B] [Algebra R B] x y, P B x y → Q B x y)
    (e : presentationComparison R a H T) (hp : Stagewise R a H T P e) :
    Stagewise R a H T Q e :=
  fun φ k => h _ _ _ (hp φ k)

/-- Each adic stage is recovered from the ambient lifting equivalence. -/
theorem closedImmersionAdicFreeTwistCokernelReductionIso (I : Ideal R) [IsAdicComplete I R] :
    Stagewise R I (fun B _ => FreeTwistHom B n J K d)
      (transportPresentation n J K d (fun B _ => FreeTwistHom B n J K d)
        (fun B _ => freeTwistPolynomialMatrixEquiv B n J K d))
      (fun B _ _ => ClosedTwistComparison R B n j J K d)
      (adicFreeTwistHomComparison R I n J K d) :=
  restrictStages R I (fun B _ => FreeTwistHom B n J K d)
    (transportPresentation n J K d (fun B _ => FreeTwistHom B n J K d)
      (fun B _ => freeTwistPolynomialMatrixEquiv B n J K d))
    (fun B _ _ => TwistComparison R B n J K d)
    (fun B _ _ => ClosedTwistComparison R B n j J K d)
    (fun B _ _ => restrictTwistComparison R B n j J K d)
    (adicFreeTwistHomComparison R I n J K d)
    (exists_adicFreeTwistCokernelReductionIso R n J K d I)

end AlgebraicGeometry.ProjSpace
