/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.SchemeTheory.ProjectiveSpace.Cover
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjTwistDatum
public import Nyll.SchemeTheory.ProjectiveSpace.BaseChange

/-! # Pullback along a closed immersion into projective space -/

@[expose] public section

open CategoryTheory MonoidalCategory TopologicalSpace

universe u

namespace AlgebraicGeometry.ProjSpace

open CategoryTheory.Limits

private theorem closed_lift {X Y S T Z : Scheme.{u}} {p : X ⟶ S} {q : Y ⟶ T}
    {g : Y ⟶ X} {f : T ⟶ S} (sq : IsPullback g q p f) (i : Z ⟶ X) [IsClosedImmersion i] :
    ∃ (W : Scheme.{u}) (j : W ⟶ Y) (_ : IsClosedImmersion j) (h : W ⟶ Z),
      IsPullback h (j ≫ q) (i ≫ p) f ∧ h ≫ i = j ≫ g := by
  have left := IsPullback.of_hasPullback i g
  exact ⟨Limits.pullback i g, Limits.pullback.snd i g, inferInstance, Limits.pullback.fst i g,
    left.paste_vert sq, left.w⟩

attribute [local instance] MvPolynomial.gradedAlgebra

theorem exists_isClosedImmersion_isPullback_comp_eq_map
    {A : Type u} [CommRing A] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsClosedImmersion ι]
    (B : Type u) [CommRing B] [Algebra A B] :
    ∃ (Z' : Scheme.{u}) (ι' : Z' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) B))
      (_ : IsClosedImmersion ι') (e : Z' ⟶ Z),
      IsPullback e (ι' ≫ ProjSpace.π B n) (ι ≫ ProjSpace.π A n) (Spec.map (CommRingCat.ofHom
        (algebraMap A B))) ∧
      e ≫ ι = ι' ≫ ProjSpace.map A B n := by
  exact closed_lift (ProjSpace.isPullback_map A B n) ι

end AlgebraicGeometry.ProjSpace
