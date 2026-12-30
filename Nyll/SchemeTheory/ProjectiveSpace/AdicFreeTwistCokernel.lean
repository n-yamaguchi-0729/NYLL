/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Colimits

public import StacksFrontier.AlgebraicGeometry.Flatness.Devissage.Complete.Transport
public import Nyll.SchemeTheory.ProjectiveSpace.TwistingSheafPresentation
public import Nyll.SchemeTheory.Modules.FiniteType.FiniteTypeLocality
public import Nyll.SchemeTheory.Modules.FiniteType.FiniteTypeQuotient
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.SchemeTheory.ProjectiveSpace.AdicFreeTwistHom
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.SchemeTheory.ProjectiveSpace.FreeTwistPolynomialBaseChange
public import Nyll.SchemeTheory.ProjectiveSpace.PolynomialHomPullback
public import Nyll.SchemeTheory.ProjectiveSpace.TwistingSheaf
public import Nyll.SchemeTheory.ProjectiveSpace.TwistingSheafFiniteType
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Algebraization of cokernels of compatible native presenting morphisms

The input consists of original native free-to-finite-free-twist
morphisms, compatible under their actual scheme pullbacks. The
constructed native lift gives a quasicoherent finite-type cokernel
over the complete ring. Its pullback to each adic quotient is the
cokernel of the original stage morphism, and the comparison retains
the actual quotient projections.

Neither compatible polynomial entries nor a lifted sheaf or stage
comparison is supplied as extra data. Constructing a uniformly sized
compatible presentation of an arbitrary formal coherent sheaf remains
a separate geometric step.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory

namespace AlgebraicGeometry.ProjSpace

open Scheme.Modules

private theorem existsCokernelComparison {X Y : Scheme.{u}} (f : X ⟶ Y)
    {M N : Y.Modules} {M' N' : X.Modules} (a : M ⟶ N) (b : M' ⟶ N')
    (p : (Scheme.Modules.pullback f).obj M ≅ M')
    (q : (Scheme.Modules.pullback f).obj N ≅ N')
    (h : (Scheme.Modules.pullback f).map a ≫ q.hom = p.hom ≫ b) :
    ∃ e : (Scheme.Modules.pullback f).obj (cokernel a) ≅ cokernel b,
      (Scheme.Modules.pullback f).map (cokernel.π a) ≫ e.hom = q.hom ≫ cokernel.π b := by
  refine ⟨PreservesCokernel.iso (Scheme.Modules.pullback f) a ≪≫
    cokernel.mapIso ((Scheme.Modules.pullback f).map a) b p q h, ?_⟩
  rw [Iso.trans_hom, ← Category.assoc, PreservesCokernel.π_iso_hom]
  exact cokernel.π_desc _ _ _

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
  (n : ℕ) (I J : Type u) [Finite J] (d : ℕ)

local notation "𝒜R" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
local notation "𝒜A" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A

theorem freeTwistHomPullback_square (φ : FreeTwistHom R n I J d) :
    (Scheme.Modules.pullback (map R A n)).map φ ≫
        (freeTwistBaseChangeIso R A n J d).hom =
      (pullbackFreeIso (map R A n) I).hom ≫
        freeTwistHomPullback R A (algebraMap R A) n I J d φ := by
  obtain ⟨m, rfl⟩ := (freeTwistPolynomialMatrixEquiv R n I J d).symm.surjective φ
  rw [show (freeTwistPolynomialMatrixEquiv R n I J d).symm m =
    polynomialMatrixHom R n I J d m from rfl, freeTwistHomPullback_polynomialMatrix]
  exact polynomialMatrixHom_baseChange R A n I J d m

/-- A base change isomorphism respecting the specified quotient projections. -/
structure TwistComparison (φ : FreeTwistHom R n I J d) (ψ : FreeTwistHom A n I J d) : Prop where
  /-- The comparison identifies the two cokernel projections. -/
  out : ∃ e : (Scheme.Modules.pullback (map R A n)).obj (cokernel φ) ≅ cokernel ψ,
      (Scheme.Modules.pullback (map R A n)).map (cokernel.π φ) ≫ e.hom =
        (freeTwistBaseChangeIso R A n J d).hom ≫ cokernel.π ψ

/-- Base change identifies the two cokernels and preserves the quotient projection. -/
theorem existsTwistComparison (φ : FreeTwistHom R n I J d) (ψ : FreeTwistHom A n I J d)
    (h : freeTwistHomPullback R A (algebraMap R A) n I J d φ = ψ) :
    TwistComparison R A n I J d φ ψ := by
  constructor
  apply existsCokernelComparison (map R A n) φ ψ
    (pullbackFreeIso (map R A n) I) (freeTwistBaseChangeIso R A n J d)
  rw [← h]
  exact freeTwistHomPullback_square R A n I J d φ
omit A [CommRing A] [Algebra R A] [Finite J] in
theorem freeTwistCokernel_quasicoherent (φ : FreeTwistHom R n I J d) :
    SheafOfModules.IsQuasicoherent (R := (Proj 𝒜R).ringCatSheaf) (cokernel φ) := by
  let P : (Proj 𝒜R).Modules := SheafOfModules.free I
  let Q : (Proj 𝒜R).Modules := SheafOfModules.free J
  have : SheafOfModules.IsQuasicoherent (R := (Proj 𝒜R).ringCatSheaf) P := inferInstance
  have : SheafOfModules.IsQuasicoherent (R := (Proj 𝒜R).ringCatSheaf) Q := inferInstance
  let T : (Proj 𝒜R).Modules := Q ⊗ (twistingSheaf R n).tensorPow d
  have : SheafOfModules.IsQuasicoherent (R := (Proj 𝒜R).ringCatSheaf) T :=
    isQuasicoherent_tensor_twistingSheaf R n Q d
  exact Stacks.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_cokernel (M := P) (N := T) φ

/-- A cokernel of a morphism into a finite-type sheaf has finite type. -/
theorem finiteType_cokernel {X : Scheme.{u}} {M N : X.Modules}
    [SheafOfModules.IsFiniteType (R := X.ringCatSheaf) N] (φ : M ⟶ N) :
    SheafOfModules.IsFiniteType (R := X.ringCatSheaf) (cokernel φ) := by
  let E : X.Modules ≌ SheafOfModules.{u} X.ringCatSheaf := sheafOfModulesEquivalence X
  have : (E.functor.obj N).IsFiniteType :=
    inferInstanceAs (SheafOfModules.IsFiniteType (R := X.ringCatSheaf) N)
  exact SheafOfModules.isFiniteType_of_epi
    (C := X.Opens) (R := X.ringCatSheaf)
    (M := E.functor.obj N) (N := E.functor.obj (cokernel φ))
    (E.functor.map (cokernel.π φ))

omit A [CommRing A] [Algebra R A] in
theorem freeTwistCokernel_finiteType (φ : FreeTwistHom R n I J d) :
    SheafOfModules.IsFiniteType (R := (Proj 𝒜R).ringCatSheaf) (cokernel φ) := by
  let Q : (Proj 𝒜R).Modules := SheafOfModules.free J
  have : SheafOfModules.IsFiniteType (R := (Proj 𝒜R).ringCatSheaf) Q :=
    finiteType_free (X := Proj 𝒜R) J
  let T : (Proj 𝒜R).Modules := Q ⊗ (twistingSheaf R n).tensorPow d
  have : SheafOfModules.IsFiniteType (R := (Proj 𝒜R).ringCatSheaf) T :=
    isFiniteType_tensor_twistingSheaf R n Q d
  exact finiteType_cokernel (N := T) φ

omit [Algebra R A] in
private theorem compareTransport (g : R →+* A) (x : FreeTwistHom R n I J d) :
    freeTwistHomPullback R A g n I J d x =
      transportPresentation n I J d (fun B _ => FreeTwistHom B n I J d)
        (fun B _ => freeTwistPolynomialMatrixEquiv B n I J d) R A g x := rfl

/-- Comparison of the lifted presentation with each prescribed stage. -/
def Stagewise (a : Ideal R)
    (H : ∀ (B : Type u) [CommRing B], Type u)
    (T : ∀ (B C : Type u) [CommRing B] [CommRing C], (B →+* C) → H B → H C)
    (P : ∀ (B : Type u) [CommRing B] [Algebra R B], H R → H B → Prop)
    (e : presentationComparison R a H T) : Prop :=
  ∀ (φ : presentationSections R a H T) (k : ℕ), P (R ⧸ a ^ (k + 1)) (e.val.symm φ) (φ.val k)

private theorem stagewise (a : Ideal R)
    (H : ∀ (B : Type u) [CommRing B], Type u)
    (T : ∀ (B C : Type u) [CommRing B] [CommRing C], (B →+* C) → H B → H C)
    (P : ∀ (B : Type u) [CommRing B] [Algebra R B], H R → H B → Prop)
    (h : ∀ (B : Type u) [CommRing B] [Algebra R B] x y, T R B (algebraMap R B) x = y → P B x y)
    (e : presentationComparison R a H T) : Stagewise R a H T P e :=
  fun φ k => h _ _ _ (presentationComparison_reduction R a H T e φ k)

omit A [CommRing A] [Algebra R A]

theorem exists_adicFreeTwistCokernelReductionIso (a : Ideal R) [IsAdicComplete a R] :
    Stagewise R a (fun B _ => FreeTwistHom B n I J d)
    (transportPresentation n I J d (fun B _ => FreeTwistHom B n I J d)
      (fun B _ => freeTwistPolynomialMatrixEquiv B n I J d))
    (fun B _ _ => TwistComparison R B n I J d)
      (adicFreeTwistHomComparison R a n I J d) :=
  stagewise R a (fun B _ => FreeTwistHom B n I J d)
    (transportPresentation n I J d (fun B _ => FreeTwistHom B n I J d)
      (fun B _ => freeTwistPolynomialMatrixEquiv B n I J d))
    (fun B _ _ => TwistComparison R B n I J d)
    (fun B _ _ x y h => existsTwistComparison R B n I J d x y
      ((compareTransport R B n I J d (algebraMap R B) x).trans h))
    (adicFreeTwistHomComparison R a n I J d)

end AlgebraicGeometry.ProjSpace
