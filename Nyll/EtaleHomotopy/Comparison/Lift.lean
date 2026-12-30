/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Universe change for abelian cochains

The simplices in a fixed stage are small, while the étale site and
the cofiltered category of rigid hypercovers are one universe larger.
Universe lift commutes with the products of coefficient groups and
with the homology of the resulting cochain complexes.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy.Comparison

/-- Lift an abelian group into the coefficient universe of the étale site. -/
abbrev liftAb : Ab.{u} ⥤ Ab.{u + 1} := AddCommGrpCat.uliftFunctor.{u + 1, u}

/-- Lift each abelian group in a cochain complex. -/
abbrev liftedCochains : CochainComplex Ab.{u} ℕ ⥤ CochainComplex Ab.{u + 1} ℕ :=
  liftAb.mapHomologicalComplex (ComplexShape.up ℕ)

/-- Taking cohomology commutes with lifting the coefficients. -/
def liftedHomologyIso (n : ℕ) :
    HomologicalComplex.homologyFunctor Ab.{u} (ComplexShape.up ℕ) n ⋙ liftAb ≅
      liftedCochains ⋙ HomologicalComplex.homologyFunctor Ab.{u + 1} (ComplexShape.up ℕ) n := by
  have : liftAb.{u}.PreservesHomology := Functor.preservesHomologyOfExact _
  exact Functor.isoWhiskerLeft (HomologicalComplex.shortComplexFunctor Ab.{u}
    (ComplexShape.up ℕ) n) (ShortComplex.homologyFunctorIso liftAb).symm

variable {I : Type u} (A : I → Ab.{u + 1})

/-- Coordinate evaluation on a dependent family of abelian groups. -/
def functionEval (i : I) : AddCommGrpCat.of (∀ j, A j) ⟶ A i :=
  AddCommGrpCat.ofHom (Pi.evalAddMonoidHom (fun j ↦ A j) i)

/-- The dependent function group realizes the categorical product. -/
def functionFanIsLimit : IsLimit (Fan.mk _ (functionEval A)) := by
  refine Fan.IsLimit.mk _ (fun s ↦ AddCommGrpCat.ofHom
    (AddMonoidHom.pi fun i ↦ (s.proj i).hom)) (fun _ _ ↦ rfl) ?_
  intro s m hm
  apply ConcreteCategory.hom_ext
  intro x
  funext i
  exact ConcreteCategory.congr_hom (hm i) x

variable {M : I → Ab.{u}} {T : Ab.{u}} {π : ∀ i, T ⟶ M i}
  (h : IsLimit (Fan.mk _ π))

/-- A product of small groups lifts to the group of families of lifted elements. -/
def liftedFanIso : liftAb.obj T ≅ AddCommGrpCat.of (∀ i, liftAb.obj (M i)) :=
  (isLimitFanMkObjOfIsLimit liftAb M π h).conePointUniqueUpToIso
    (functionFanIsLimit fun i ↦ liftAb.obj (M i))

/-- Evaluation under this identification is lifted coordinate projection. -/
@[reassoc]
theorem liftedFanIso_hom_eval (i : I) :
    (liftedFanIso h).hom ≫ functionEval (fun i ↦ liftAb.obj (M i)) i =
      liftAb.map (π i) :=
  (isLimitFanMkObjOfIsLimit liftAb M π h).conePointUniqueUpToIso_hom_comp
    (functionFanIsLimit fun j ↦ liftAb.obj (M j)) (Discrete.mk i)

end EtaleHomotopy.Comparison
