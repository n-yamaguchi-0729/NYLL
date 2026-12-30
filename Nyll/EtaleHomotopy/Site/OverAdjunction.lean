/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.Category
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Nyll.EtaleHomotopy.Site.FiniteProduct

/-!
# Extending a scheme over a single level

Evaluation in degree `n` has a right adjoint on over categories. We
construct this adjoint and identify its components with pullbacks of
finite products, as in Friedlander, Proposition 1.5.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

open CategoryTheory.Limits

noncomputable section

scoped instance (m n : SimplexCategoryᵒᵖ) : Finite (m ⟶ n) :=
  Finite.of_injective (fun f : m ⟶ n ↦ f.unop) (fun _ _ e ↦ congrArg Quiver.Hom.op e)

variable (X : SimplicialObject Scheme.{u}) (n : SimplexCategoryᵒᵖ)

/-- Restriction of a simplicial scheme over `X` to one degree. -/
abbrev restrictOver : Over X ⥤ Over (X.obj n) :=
  Over.post ((evaluation _ Scheme.{u}).obj n)

/-- The right adjoint to restriction, given by a relative product. -/
abbrev extendOver : Over (X.obj n) ⥤ Over X :=
  Over.post (evaluationRightAdjoint Scheme.{u} n) ⋙
    Over.pullback ((evaluationAdjunctionLeft Scheme.{u} n).unit.app X)

/-- The over-category form of the evaluation adjunction. -/
def overAdjunction : restrictOver X n ⊣ extendOver X n :=
  Over.postAdjunctionLeft (X := X) (evaluationAdjunctionLeft Scheme.{u} n)

variable {X n} (W : Over (X.obj n)) (m : SimplexCategoryᵒᵖ)

/-- The map from the extension to the product of copies of `W` indexed
by simplex maps. -/
def extensionProjection :
    ((extendOver X n).obj W).left.obj m ⟶ ∏ᶜ fun _ : m ⟶ n ↦ W.left :=
  (pullback.fst ((evaluationRightAdjoint Scheme.{u} n).map W.hom)
    ((evaluationAdjunctionLeft Scheme.{u} n).unit.app X)).app m

/-- The defining fiber square for the right adjoint evaluated in degree `m`. -/
theorem isPullback_extensionProjection :
    IsPullback (extensionProjection W m) (((extendOver X n).obj W).hom.app m)
      (Limits.Pi.map (fun _ : m ⟶ n ↦ W.hom)) (Pi.lift (fun a : m ⟶ n ↦ X.map a)) := by
  have h := (IsPullback.of_hasPullback ((evaluationRightAdjoint Scheme.{u} n).map W.hom)
    ((evaluationAdjunctionLeft Scheme.{u} n).unit.app X)).map ((evaluation _ Scheme).obj m)
  rw [← evaluationAdjunctionLeft_unit_app_app]
  exact h

/-- A multiplicative property stable under base change holds levelwise
for the extension if it holds in degree `n` for the original map. -/
theorem extendOver_property (P : MorphismProperty Scheme.{u})
    [P.IsMultiplicative] [P.IsStableUnderBaseChange] (h : P W.hom) :
    P (((extendOver X n).obj W).hom.app m) :=
  MorphismProperty.of_isPullback (isPullback_extensionProjection W m)
    (finite_piMap_mem P _ (fun _ ↦ h))

/-- Étale maps extend to simplicial maps étale in every degree. -/
theorem etale_extendOver [Etale W.hom] :
    Etale (((extendOver X n).obj W).hom.app m) :=
  extendOver_property W m @Etale inferInstance

/-- Surjections extend to simplicial maps surjective in every degree. -/
theorem surjective_extendOver [Surjective W.hom] :
    Surjective (((extendOver X n).obj W).hom.app m) :=
  extendOver_property W m @Surjective inferInstance

/-- Any étale surjection over one level is dominated by a levelwise
étale surjection over the entire simplicial scheme. -/
theorem exists_levelwise_etale_surjective {V : Scheme.{u}} (p : V ⟶ X.obj n)
    [Etale p] [Surjective p] :
    ∃ (U : SimplicialObject Scheme.{u}) (f : U ⟶ X),
      (∀ m, Etale (f.app m)) ∧ (∀ m, Surjective (f.app m)) ∧
      ∃ g : U.obj n ⟶ V, g ≫ p = f.app n := by
  let W := Over.mk p
  have : Etale W.hom := ‹Etale p›
  have : Surjective W.hom := ‹Surjective p›
  let e := (overAdjunction X n).counit.app W
  exact ⟨_, ((extendOver X n).obj W).hom, fun m ↦ etale_extendOver W m,
    fun m ↦ surjective_extendOver W m,
    e.left, Over.w e⟩

end

end EtaleHomotopy
