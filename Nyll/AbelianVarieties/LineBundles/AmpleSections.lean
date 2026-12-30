/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentation
public import Nyll.AlgebraicCurves.Geometry.Picard.GroupLaw.RelativeGroupLawGrpObj
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AbelianVarieties.LineBundles.Translation
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Invertible.InvertibleHomNeZeroFiniteSetOfStabilizer
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Projective.ProjectiveFiniteFibreCriterion
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Frames.IsFrameOnTensorPowThree
public import Nyll.SchemeTheory.Modules.Frames.ProjectivePresentationFromFrames
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AbelianVarieties.Geometry.AbelianSchemeGeometricallyIntegral

/-!
# A line bundle finite by sections on an abelian scheme

An abelian scheme over an algebraically closed field admits an invertible sheaf that is finite
by sections. The construction uses tensor powers of line bundles and the geometric properties
of the abelian scheme.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace GoodReductionJacobian.AbelianSchemePropertyBundle

open AlgebraicGeometry.Scheme.Modules

attribute [local instance] MvPolynomial.gradedAlgebra

/-- For a given section whose vanishing set has finite stabilizer, the cube
of its line bundle has a finite morphism to projective space. -/
private theorem finiteCube {K : Type u} [Field K] [IsAlgClosed K] {A : Scheme.{u}}
    {f : A ⟶ Spec (.of K)} [IsProper f] [IsIntegral A] [GrpObj (Over.mk f)]
    [IsCommMonObj (Over.mk f)] (smooth : Smooth f) (connected : GeometricallyConnected f)
    (L : A.Modules) (line : Scheme.Modules.IsInvertible L) (s : 𝟙_ A.Modules ⟶ L) (ne : s ≠ 0)
    (finite : Set.Finite {x : Over.mk (𝟙 (Spec (.of K))) ⟶ Over.mk f |
      ∀ z : Over.mk (𝟙 (Spec (.of K))) ⟶ Over.mk f,
        pullbackUnitHom z.left s = 0 ↔ pullbackUnitHom (z * x).left s = 0}) :
    (L.tensorPow 3).FiniteBySections f := by
  have square := forall_nonempty_pullback_translate_tensor_iso K f smooth
    (inferInstance : IsProper f) connected L line
  obtain ⟨n, sections, opens, cover, frame⟩ :=
    exists_isFrameOn_tensorPow_three_of_forall_nonempty_pullback_tensor_iso K f L line square s ne
  obtain ⟨presentation, _, _⟩ := exists_projPresentation_of_iSup_eq_top f (L.tensorPow 3)
    n sections opens cover (fun i _ h => frame i le_top h)
  exact ⟨n, presentation,
    ProjPresentation.isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff
      K f L line square s finite presentation⟩

/-- An abelian scheme over an algebraically closed field admits a line bundle finite by sections. -/
theorem exists_isInvertible_finiteBySections
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (hA : AbelianSchemePropertyBundle K f) :
    ∃ 𝓛 : A.Modules, Scheme.Modules.IsInvertible 𝓛 ∧ 𝓛.FiniteBySections f := by
  obtain ⟨law⟩ := hA.hasGroupLaw
  let : GrpObj (Over.mk f) := law.grpObjOverMk
  have : IsProper f := hA.proper
  have : IsIntegral A := hA.isIntegral_of_field
  have : GeometricallyIntegral f := hA.geometricallyIntegral
  have : IsCommMonObj (Over.mk f) :=
    law.isCommMonObj_grpObjOverMk_iff_mul_comm.mpr
      (fun t x y => law.mul_comm_of_isProper_of_geometricallyIntegral t x y)
  obtain ⟨L, line, s, ne, finite⟩ :=
    exists_isInvertible_hom_ne_zero_finite_setOf_stabilizer K f hA.smooth
  exact ⟨L.tensorPow 3, line.tensorPow 3,
    finiteCube (f := f) hA.smooth (hA.geometricallyConnected_of_groupLaw law) L line s ne finite⟩

end GoodReductionJacobian.AbelianSchemePropertyBundle
