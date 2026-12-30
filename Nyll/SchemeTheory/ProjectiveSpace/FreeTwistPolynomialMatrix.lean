/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.SchemeTheory.Modules.Sections.FreeHomSections
public import Nyll.SchemeTheory.Modules.Tensor.FiniteFreeSections
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.SchemeTheory.ProjectiveSpace.TwistingSheaf
public import Nyll.SchemeTheory.ProjectiveSpace.TwistingSheafGlobalSections
public import Nyll.SchemeTheory.ProjectiveSpace.TwistingSheafPolynomialSections
public import Nyll.SchemeTheory.ProjectiveSpace.TwistingSheafPresentation
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.Logic.Equiv.Basic

/-!
# Actual polynomial matrices presenting coherent projective sheaves

A morphism from a free sheaf is determined by its original global
generator images. Sections of a finite free twist are actual tuples
of twisting-sheaf sections, and each of those sections is represented
by a unique homogeneous polynomial. These three comparisons give a
bijection between actual presenting morphisms and polynomial matrices.

The inverse constructs the original native sheaf morphism from the
matrix. Its evaluation formula retains each original free generator.
Applying the comparison to the constructed finite cokernel presentation
gives a genuine homogeneous polynomial matrix whose native cokernel is
a twist of the given coherent sheaf.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

namespace AlgebraicGeometry.ProjSpace

open Scheme.Modules

section FreeTensor

variable {Y : Scheme.{u}} {S W : Type u} [CommRing S] (f : Y ⟶ Spec (.of S))
  (L : Y.Modules) (I J : Type u) [Finite J]

/-- A choice of coordinates for global sections of `L` turns morphisms from a free sheaf
to a finite free sheaf tensored with `L` into matrices in those coordinates. -/
def freeTensorMatrixEquiv (e : sectionModuleOverBase f L ⊤ ≃ W) :
    ((show Y.Modules from SheafOfModules.free I) ⟶
      (show Y.Modules from SheafOfModules.free J) ⊗ L) ≃ (I → J → W) :=
  (freeHomTopSectionsEquiv ((show Y.Modules from SheafOfModules.free J) ⊗ L) I).trans
    (Equiv.piCongrRight fun _ : I =>
      (finiteFreeTensorSectionsEquiv J ⊤ f L).toEquiv.trans (Equiv.piCongrRight fun _ : J => e))

private theorem freeTensorMatrixEquiv_apply (e : sectionModuleOverBase f L ⊤ ≃ W)
    (φ : (show Y.Modules from SheafOfModules.free I) ⟶
      (show Y.Modules from SheafOfModules.free J) ⊗ L) (i : I) (j : J) :
    freeTensorMatrixEquiv f L I J e φ i j =
      e (finiteFreeTensorSectionsEquiv J ⊤ f L
        (φ.app ⊤ ((SheafOfModules.freeSection (R := Y.ringCatSheaf) i).val (op ⊤))) j) :=
  rfl

end FreeTensor

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] (n : ℕ)

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
local notation "X" => Proj 𝒜

section Matrix

variable (I J : Type u) [hJ : Finite J] (d : ℕ)

/-- A morphism into a finite free degree-`d` twist is exactly a
matrix of homogeneous degree-`d` polynomials. The first matrix index
is the source generator, and the second index is the target coordinate. -/
def freeTwistPolynomialMatrixEquiv :
    ((show (X).Modules from SheafOfModules.free I) ⟶
      (show (X).Modules from SheafOfModules.free J) ⊗
        (twistingSheaf R n).tensorPow d) ≃ (I → J → 𝒜 d) :=
  freeTensorMatrixEquiv (π R n) ((twistingSheaf R n).tensorPow d) I J
    (polynomialTwistingSectionLinearEquiv R n d).symm.toEquiv

/-- Each matrix entry is obtained from the original generator image
by the actual finite-free coordinate map and polynomial recovery. -/
theorem freeTwistPolynomialMatrixEquiv_apply
    (φ : (show (X).Modules from SheafOfModules.free I) ⟶
      (show (X).Modules from SheafOfModules.free J) ⊗
        (twistingSheaf R n).tensorPow d) (i : I) (j : J) :
    freeTwistPolynomialMatrixEquiv R n I J d φ i j =
      (polynomialTwistingSectionLinearEquiv R n d).symm
        (finiteFreeTensorSectionsEquiv J ⊤ (π R n) ((twistingSheaf R n).tensorPow d)
          (φ.app ⊤ ((SheafOfModules.freeSection (R := (X).ringCatSheaf) i).val (op ⊤)))
            j) :=
  freeTensorMatrixEquiv_apply (π R n) ((twistingSheaf R n).tensorPow d) I J
    (polynomialTwistingSectionLinearEquiv R n d).symm.toEquiv φ i j

/-- The actual native sheaf morphism constructed from a homogeneous
polynomial matrix. -/
def polynomialMatrixHom (m : I → J → 𝒜 d) :
    (show (X).Modules from SheafOfModules.free I) ⟶
      (show (X).Modules from SheafOfModules.free J) ⊗
        (twistingSheaf R n).tensorPow d :=
  (freeTwistPolynomialMatrixEquiv R n I J d).symm m

/-- Extracting the polynomial matrix of the constructed morphism
returns exactly the original matrix. -/
theorem polynomialMatrixHom_matrix (m : I → J → 𝒜 d) :
    freeTwistPolynomialMatrixEquiv R n I J d (polynomialMatrixHom R n I J d m) = m :=
  (freeTwistPolynomialMatrixEquiv R n I J d).apply_symm_apply m

/-- Reconstructing the morphism from its actual matrix returns the
original native sheaf morphism. -/
theorem polynomialMatrixHom_of_hom
    (φ : (show (X).Modules from SheafOfModules.free I) ⟶
      (show (X).Modules from SheafOfModules.free J) ⊗
        (twistingSheaf R n).tensorPow d) :
    polynomialMatrixHom R n I J d (freeTwistPolynomialMatrixEquiv R n I J d φ) = φ :=
  (freeTwistPolynomialMatrixEquiv R n I J d).symm_apply_apply φ

/-- Each actual free generator is sent to the tuple of original
polynomial sections specified by its matrix column. -/
theorem polynomialMatrixHom_generator (m : I → J → 𝒜 d) (i : I) (j : J) :
    finiteFreeTensorSectionsEquiv J ⊤ (π R n) ((twistingSheaf R n).tensorPow d)
        ((polynomialMatrixHom R n I J d m).app ⊤
          ((SheafOfModules.freeSection (R := (X).ringCatSheaf) i).val (op ⊤))) j =
      polynomialTwistingSection R n d (m i j) := by
  have h := congrFun (congrFun (polynomialMatrixHom_matrix R n I J d m) i) j
  have entry := freeTwistPolynomialMatrixEquiv_apply R n I J d
    (polynomialMatrixHom R n I J d m) i j
  exact (polynomialTwistingSectionLinearEquiv_symm_apply R n d _).symm.trans
    (congrArg (polynomialTwistingSection R n d) (entry.symm.trans h))

end Matrix

/-- A native finite-type quasicoherent sheaf on projective space
has a twist presented by an actual finite homogeneous polynomial matrix. -/
theorem exists_homogeneous_polynomial_matrix_presentation [IsNoetherianRing R]
    (F : (X).Modules)
    [SheafOfModules.IsQuasicoherent (R := (X).ringCatSheaf) F]
    [SheafOfModules.IsFiniteType (R := (X).ringCatSheaf) F] :
    ∃ a b : ℕ, ∃ I J : Type u, ∃ _ : Finite I, ∃ hJ : Finite J,
      ∃ m : I → J → 𝒜 b,
        Nonempty (cokernel (polynomialMatrixHom R n I J (hJ := hJ) b m) ≅
          F ⊗ (twistingSheaf R n).tensorPow (a + b)) := by
  obtain ⟨a, b, I, J, hI, hJ, φ, e⟩ := exists_twisting_finite_cokernel_presentation R n F
  obtain ⟨m, rfl⟩ := (freeTwistPolynomialMatrixEquiv R n I J b).symm.surjective φ
  exact ⟨a, b, I, J, hI, hJ, m, e⟩

end AlgebraicGeometry.ProjSpace
