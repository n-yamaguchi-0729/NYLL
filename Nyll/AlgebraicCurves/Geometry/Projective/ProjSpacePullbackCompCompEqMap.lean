/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.SchemeTheory.ProjectiveSpace.Cover
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjTwistDatum
public import Nyll.AlgebraicCurves.Hilbert.Functor.Basic

import Nyll.SchemeTheory.ProjectiveSpace.CoefficientMapComposition

/-!
# Proj Space is Pullback comp and comp eq map of is Scalar Tower
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Geometry.Projective.Proofs
namespace ProjSpace_isPullback_comp_and_comp_eq_map_of_isScalarTower

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace P2mK4G

theorem specMap_comp (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] :
    Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) =
      Spec.map (CommRingCat.ofHom (algebraMap A C)) := by
  have h := congrArg (fun φ : A →+* C => Spec.map (CommRingCat.ofHom φ))
    (IsScalarTower.algebraMap_eq A B C).symm
  simpa only [CommRingCat.ofHom_comp, Spec.map_comp] using h

end P2mK4G

theorem _root_.AlgebraicGeometry.ProjSpace.isPullback_comp_and_comp_eq_map_of_isScalarTower
    {A : Type u} [CommRing A] (B C : Type u) [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] {n : ℕ}
    {Z ZB ZC : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) (ιB : ZB ⟶ Proj
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) B)) (ιC : ZC ⟶ Proj
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) C))
    (e : ZB ⟶ Z) (f : ZC ⟶ ZB)
    (hpb : IsPullback e (ιB ≫ ProjSpace.π B n) (ι ≫ ProjSpace.π A n) (Spec.map (CommRingCat.ofHom
      (algebraMap A B))))
    (hcomp : e ≫ ι = ιB ≫ ProjSpace.map A B n)
    (hpb' : IsPullback f (ιC ≫ ProjSpace.π C n) (ιB ≫ ProjSpace.π B n) (Spec.map (CommRingCat.ofHom
      (algebraMap B C))))
    (hcomp' : f ≫ ιB = ιC ≫ ProjSpace.map B C n) :
    IsPullback (f ≫ e) (ιC ≫ ProjSpace.π C n) (ι ≫ ProjSpace.π A n) (Spec.map (CommRingCat.ofHom
      (algebraMap A C))) ∧
    (f ≫ e) ≫ ι = ιC ≫ ProjSpace.map A C n := by
  have hpbAC := (hpb'.flip.paste_vert hpb.flip).flip
  refine ⟨?_, ?_⟩
  · simpa only [P2mK4G.specMap_comp A B C] using hpbAC
  · calc
      (f ≫ e) ≫ ι = (f ≫ ιB) ≫ ProjSpace.map A B n := by
        rw [Category.assoc, hcomp, Category.assoc]
      _ = ιC ≫ ProjSpace.map A C n := by
        rw [hcomp', Category.assoc, ProjSpace.map_comp_of_algebraMap_comp_eq A B C n
          (IsScalarTower.algebraMap_eq A B C).symm]

end ProjSpace_isPullback_comp_and_comp_eq_map_of_isScalarTower
end AlgebraicCurves.Geometry.Projective.Proofs
end ProofImplementation
