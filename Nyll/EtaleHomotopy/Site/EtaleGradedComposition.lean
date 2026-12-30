/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.EtalePullbackComposition

/-!
# Identity and composition on the graded abutment

The comparison maps on the graded pieces of étale cohomology are
induced by pullback on cohomology. In particular they satisfy its
identity and composition laws in every filtration degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

private theorem gradedMap_id {C D : ExactCouple.{u} 1} (f : C.Hom D) (g : D.Hom C)
    (n p : ℕ) (h : ∀ x, g.targetMap n (f.targetMap n x) = x) :
    ∀ y, g.gradedMap n p (f.gradedMap n p y) = y := by
  intro y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [f.gradedMap_mk, g.gradedMap_mk]
  exact congrArg QuotientAddGroup.mk (Subtype.ext (h x.val))

private theorem gradedMap_square {A B C D : ExactCouple.{u} 1}
    (f : A.Hom B) (g : B.Hom D) (k : A.Hom C) (l : C.Hom D)
    (n p : ℕ) (h : ∀ x, g.targetMap n (f.targetMap n x) = l.targetMap n (k.targetMap n x)) :
    ∀ y, g.gradedMap n p (f.gradedMap n p y) = l.gradedMap n p (k.gradedMap n p y) := by
  intro y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [f.gradedMap_mk, g.gradedMap_mk, k.gradedMap_mk, l.gradedMap_mk]
  exact congrArg QuotientAddGroup.mk (Subtype.ext (h x.val))

variable {X Y Z : SimplicialObject Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) (F : AbelianSheaf X)

/-- Pullback on graded pieces applied to a representative of the filtration quotient. -/
theorem etaleGradedPullback_mk (n p : ℕ) (a : etaleFiltration F n p) :
    (etaleGradedPullback f n p).app F (QuotientAddGroup.mk a) =
      QuotientAddGroup.mk (s := (etaleFiltration ((inverseImage f).obj F) n (p + 1)).comap
        (etaleFiltration ((inverseImage f).obj F) n p).subtype)
        ⟨(cohomologyPullback f n).app F a.val, cohomologyPullback_mem f F n p a.property⟩ := rfl

/-- The identity law on the graded pieces of étale cohomology. -/
@[reassoc]
theorem etaleGradedPullback_id (n p : ℕ) :
    (etaleGradedPullback (𝟙 X) n p).app F ≫
      (etaleGradedFunctor X n p).map ((sitePullbackId Ab.{u + 1} X).hom.app F) = 𝟙 _ := by
  apply ConcreteCategory.hom_ext
  exact gradedMap_id ((integerComparison (𝟙 X)).couple F).couple
    ((integerResolution X).extCoupleMap ((sitePullbackId Ab.{u + 1} X).hom.app F)).couple n p
    (fun x => ConcreteCategory.congr_hom (cohomologyPullback_id F n) x)

/-- The composition law on the graded pieces of étale cohomology. -/
@[reassoc]
theorem etaleGradedPullback_comp (n p : ℕ) :
    (etaleGradedPullback (g ≫ f) n p).app F ≫
        (etaleGradedFunctor Z n p).map ((sitePullbackComp f g Ab.{u + 1}).hom.app F) =
      (etaleGradedPullback f n p).app F ≫
        (etaleGradedPullback g n p).app ((inverseImage f).obj F) := by
  apply ConcreteCategory.hom_ext
  exact gradedMap_square ((integerComparison (g ≫ f)).couple F).couple
    ((integerResolution Z).extCoupleMap ((sitePullbackComp f g Ab.{u + 1}).hom.app F)).couple
    ((integerComparison f).couple F).couple
    ((integerComparison g).couple ((inverseImage f).obj F)).couple n p
    (fun x => ConcreteCategory.congr_hom (cohomologyPullback_comp f g F n) x)

end EtaleHomotopy
