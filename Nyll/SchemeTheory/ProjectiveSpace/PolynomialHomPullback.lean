/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.Flatness.Devissage.Complete.Transport
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.SchemeTheory.ProjectiveSpace.FreeTwistPolynomialBaseChange
public import Nyll.SchemeTheory.ProjectiveSpace.FreeTwistPolynomialMatrix
public import Nyll.SchemeTheory.ProjectiveSpace.TwistingSheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Pullback of original free-to-twist morphisms along a ring homomorphism

Transport homogeneous entries through the given ring homomorphism, then
reconstruct the morphism with the polynomial matrix equivalence. The base
change square identifies this transport with scheme pullback.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.ProjSpace

open Scheme.Modules
open Stacks.AlgebraicGeometry.ProjPolyChart (coeffGradedHom)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The original native morphism type, with its source and target
kept over the same projective-space sheaf of rings. -/
scoped macro:max "FreeTwistHom " r:term:arg n:term:arg i:term:arg j:term:arg d:term:arg : term =>
  `((show (Proj (MvPolynomial.homogeneousSubmodule (Fin ($n + 1)) $r)).Modules from
      SheafOfModules.free $i) ⟶
    (show (Proj (MvPolynomial.homogeneousSubmodule (Fin ($n + 1)) $r)).Modules from
      SheafOfModules.free $j) ⊗ (twistingSheaf $r $n).tensorPow $d)

variable (R A : Type u) [CommRing R] [CommRing A] (g : R →+* A)
  (n : ℕ) (I J : Type u) [Finite J] (d : ℕ)

local notation "𝒜R" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R

/-- Transport a presenting morphism by applying the coefficient map to its matrix. -/
noncomputable def freeTwistHomPullback (φ : FreeTwistHom R n I J d) : FreeTwistHom A n I J d :=
  polynomialMatrixHom A n I J d fun i j =>
    (coeffGradedHom R n g).gradedAddHom d (freeTwistPolynomialMatrixEquiv R n I J d φ i j)

/-- Scheme pullback maps each homogeneous matrix entry by the coefficient map. -/
theorem freeTwistHomPullback_polynomialMatrix (m : I → J → 𝒜R d) :
    freeTwistHomPullback R A g n I J d (polynomialMatrixHom R n I J d m) =
      polynomialMatrixHom A n I J d
        (fun i j => (coeffGradedHom R n g).gradedAddHom d (m i j)) :=
  congrArg
    (fun p : I → J → 𝒜R d =>
      polynomialMatrixHom A n I J d fun i j => (coeffGradedHom R n g).gradedAddHom d (p i j))
    (polynomialMatrixHom_matrix R n I J d m)

/-- The actual transported morphism has exactly the original
polynomial entries with coefficients mapped by the specified ring map. -/
theorem freeTwistHomPullback_entry (φ : FreeTwistHom R n I J d) (i : I) (j : J) :
    (freeTwistPolynomialMatrixEquiv A n I J d
        (freeTwistHomPullback R A g n I J d φ) i j).val =
      MvPolynomial.map g ((freeTwistPolynomialMatrixEquiv R n I J d φ i j).val) := by
  let m := freeTwistPolynomialMatrixEquiv R n I J d φ
  have h := polynomialMatrixHom_matrix A n I J d
    (fun i j => (coeffGradedHom R n g).gradedAddHom d (m i j))
  exact congrArg Subtype.val (congrFun (congrFun h i) j)

omit A g in
/-- Transport along the identity ring map is the identity on the
original native morphism. -/
theorem freeTwistHomPullback_id (φ : FreeTwistHom R n I J d) :
    freeTwistHomPullback R R (RingHom.id R) n I J d φ = φ := by
  refine Eq.trans ?_ (polynomialMatrixHom_of_hom R n I J d φ)
  apply congrArg (polynomialMatrixHom R n I J d)
  funext i j
  exact Subtype.ext (MvPolynomial.map_id _)

/-- Successive actual transports agree with transport along the
composite ring map, as morphisms of the original free twists. -/
theorem freeTwistHomPullback_comp (B : Type u) [CommRing B] (h : A →+* B)
    (φ : FreeTwistHom R n I J d) :
    freeTwistHomPullback A B h n I J d (freeTwistHomPullback R A g n I J d φ) =
      freeTwistHomPullback R B (h.comp g) n I J d φ := by
  let m := freeTwistPolynomialMatrixEquiv R n I J d φ
  refine (freeTwistHomPullback_polynomialMatrix A B h n I J d
    (fun i j => (coeffGradedHom R n g).gradedAddHom d (m i j))).trans ?_
  apply congrArg (polynomialMatrixHom B n I J d)
  funext i j
  exact Subtype.ext (MvPolynomial.map_map g h (m i j).val)

end AlgebraicGeometry.ProjSpace
