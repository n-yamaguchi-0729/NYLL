/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.Noetherian.Basic
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.SchemeTheory.ProjectiveSpace.Cover
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjTwistDatum
public import Nyll.SchemeTheory.Cohomology.Cech.ModulePresheafCechFiniteProper
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceQuasicoherentTwist
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceCoherentTwistFlat

/-! # Finiteness of cohomology of twists on projective space -/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry

namespace ProjSpace

/-- Properness of the structure morphism suffices on any ordered affine cover. -/
theorem cechFinite_twist {A : Type u} [CommRing A] [IsNoetherianRing A]
    {n : ℕ} {Z : Scheme.{u}} (f : Z ⟶ Spec (.of A)) [IsProper f]
    (g : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A))
    [IsAffineHom g] (d : ℕ) (K : Z.OrderedAffineCover) : (twist f g d).CechFinite K :=
  OModulePresheaf.cechFinite_of_isProper _ (isCoherent_twist_and_flat f g d).1
    (isQuasicoherent_twist f g d) K

theorem finite_H0_twist_and_finite_HSucc_twist_of_isClosedImmersion
    {A : Type u} [CommRing A] [IsNoetherianRing A] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsClosedImmersion ι] (d :
      ℕ) :
    Module.Finite A ((ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).H0 (ProjSpace.stdCoverPullback ι))
      ∧
    (∀ i : ℕ, Module.Finite A ((ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).HSucc
      (ProjSpace.stdCoverPullback ι) i)) := by
  exact cechFinite_twist (ι ≫ π A n) ι d (stdCoverPullback ι)

end ProjSpace

end AlgebraicGeometry
