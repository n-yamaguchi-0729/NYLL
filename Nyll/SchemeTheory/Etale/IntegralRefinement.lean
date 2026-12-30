/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Etale.FiniteAffineCover
public import Nyll.SchemeTheory.Etale.AffineGeometricFiberBound
public import Nyll.SchemeTheory.Etale.NormalizationRemainderDegree
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.IntegralRefinement
public import Nyll.SchemeTheory.Normalization.IntegralOpen
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Compactness.Compact


/-!
# Integral refinements of étale covers

Stacks Tag 09Z0 supplies an integral surjective refinement. The local
factorization is expressed with the factor map on the left of the equality.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- A map to `X` factors through `f` on a Zariski neighborhood of each source point. -/
def Scheme.Hom.ZariskiLocallyFactorsThrough {T U X : Scheme.{u}}
    (g : T ⟶ X) (f : U ⟶ X) : Prop :=
  ∀ x : T, ∃ V : T.Opens, x ∈ V ∧
    ∃ a : V.toScheme ⟶ U, a ≫ f = V.ι ≫ g

/-- The integral-refinement assertion of Stacks, Tag 09Z0. A surjective
étale cover of a quasi-compact quasi-separated scheme is Zariski locally
dominated by an actual integral surjective morphism. Finite presentation
of the refinement is a separate, later assertion. -/
theorem Etale.exists_integral_refinement
    {U X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    (f : U ⟶ X) [Etale f] [Surjective f] :
    ∃ (T : Scheme.{u}) (g : T ⟶ X),
      IsIntegralHom g ∧ Surjective g ∧ g.ZariskiLocallyFactorsThrough f := by
  obtain ⟨T, g, hgIntegral, hgSurjective, hLocal⟩ :=
    Stacks.MoreMorphisms.exists_isIntegralHom_surjective_zariskiLocallyFactors f
  refine ⟨T, g, hgIntegral, hgSurjective, fun x ↦ ?_⟩
  obtain ⟨V, hx, a, ha⟩ := hLocal x
  exact ⟨V, hx, a, ha.symm⟩

/-- A compact separated étale cover has an integral surjective refinement
which locally factors through the original cover. -/
theorem Etale.exists_integral_refinement_of_compactSource
    {U X : Scheme.{u}} [CompactSpace U] [QuasiSeparatedSpace X]
    (f : U ⟶ X) [Etale f] [IsSeparated f] [Surjective f] :
    ∃ (T : Scheme.{u}) (g : T ⟶ X),
      IsIntegralHom g ∧ Surjective g ∧ g.ZariskiLocallyFactorsThrough f := by
  have : CompactSpace X := Function.Surjective.compactSpace f.continuous f.surjective
  exact Etale.exists_integral_refinement f

end AlgebraicGeometry
