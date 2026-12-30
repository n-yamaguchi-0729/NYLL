/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.Limits.ProperFinitePresentationLimit
public import StacksFrontier.AlgebraicGeometry.Limits.SeparatedFinitePresentationEmbedding

/-! # Finitely presented ambient schemes over an affine base

The two Stacks embedding theorems apply since every affine base is
quasi-compact and quasi-separated. Keep the original structure map
and the factorization equation in both cases.
-/

open CategoryTheory

namespace AlgebraicGeometry

universe u

public theorem exists_finitePresentation_ambient
    {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] :
    ∃ (Y : Scheme.{u}) (i : X ⟶ Y) (g : Y ⟶ Spec (CommRingCat.of R)),
      IsClosedImmersion i ∧ QuasiCompact g ∧ IsSeparated g ∧
      LocallyOfFinitePresentation g ∧ i ≫ g = f := by
  obtain ⟨Y, g, i, sep, fp, closed, fac⟩ :=
    exists_isClosedImmersion_into_isSeparated_finitePresentation f
  exact ⟨Y, i, g, closed, fp.2.1, sep, fp.1, fac⟩

public theorem exists_proper_finitePresentation_ambient
    {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f] :
    ∃ (Y : Scheme.{u}) (i : X ⟶ Y) (g : Y ⟶ Spec (CommRingCat.of R)),
      IsClosedImmersion i ∧ IsProper g ∧ LocallyOfFinitePresentation g ∧ i ≫ g = f := by
  obtain ⟨Y, g, i, closed, fac, prop, fp⟩ :=
    exists_isClosedImmersion_isProper_finitePresentation f
  exact ⟨Y, i, g, closed, prop, fp.1, fac⟩

end AlgebraicGeometry
