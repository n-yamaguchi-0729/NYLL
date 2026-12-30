/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Excision.Restriction
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-!
# Gluing a strong deformation retraction

A strong deformation retraction is described by a map into the path
space. Both the retraction and the paths can be glued using the ordinary
pushout property. The resulting inclusion is a singular homology
equivalence.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe u

namespace EtaleHomotopy.Excision

variable {A B D P : TopCat.{u}} {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ P} {b : D ⟶ P}

/-- A strong deformation retraction onto the image of an inclusion.
Paths run from the retracted point to the point itself. -/
structure StrongDeformation (t : A ⟶ B) where
  /-- The retraction. -/
  p : B ⟶ A
  /-- The retraction is a left inverse. -/
  retract : t ≫ p = 𝟙 A
  /-- The continuous family of paths witnessing the deformation. -/
  paths : B ⟶ TopCat.of C(unitInterval, B)
  /-- At time zero each path starts at the retracted point. -/
  zero : ∀ x, paths x 0 = t (p x)
  /-- At time one each path ends at the given point. -/
  one : ∀ x, paths x 1 = x
  /-- Points in the image of the inclusion are fixed throughout. -/
  fixed : ∀ a s, paths (t a) s = t a

namespace StrongDeformation

variable (H : StrongDeformation t)

/-- Interpret the paths as a homotopy. -/
def homotopy : TopCat.Homotopy (H.p ≫ t) (𝟙 B) where
  toFun z := H.paths z.2 z.1
  continuous_toFun := H.paths.hom.uncurry.continuous.comp continuous_swap
  map_zero_left := H.zero
  map_one_left := H.one

include H in
/-- A strong deformation retraction gives an integral homology equivalence. -/
theorem quasiIso : QuasiIso (integralChains.map (TopCat.toSSet.map t)) := by
  refine ⟨fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ n).mpr ?_⟩
  let F := TopCat.toSSet ⋙ SSet.homologyFunctor Subdivision.integral.{u} n
  change IsIso (F.map t)
  refine ⟨F.map H.p, ?_, ?_⟩
  · rw [← F.map_comp, H.retract, F.map_id]
  · rw [← F.map_comp, ← F.map_id]
    exact H.homotopy.toSSet.congr_homologyMap _ _

variable (sq : IsPushout t l r b)

/-- Paths on the attached space, viewed in the pushout. -/
def pathsLeft : B ⟶ TopCat.of C(unitInterval, P) :=
  TopCat.ofHom (ContinuousMap.curry
    (r.hom.comp H.paths.hom.uncurry))

/-- Constant paths on the old space. -/
def pathsRight (b : D ⟶ P) : D ⟶ TopCat.of C(unitInterval, P) :=
  TopCat.ofHom (ContinuousMap.curry
    (b.hom.comp ContinuousMap.fst))

/-- The compatible path families glued along the attaching locus. -/
def gluedPaths : P ⟶ TopCat.of C(unitInterval, P) :=
  sq.desc (H.pathsLeft (r := r)) (pathsRight b) (by
    refine ConcreteCategory.hom_ext _ _ fun a ↦ ContinuousMap.ext fun s ↦ ?_
    change r (H.paths (t a) s) = b (l a)
    rw [H.fixed]
    exact ConcreteCategory.congr_hom sq.w a)

/-- On the new space the original paths are recovered. -/
theorem gluedPaths_left (x : B) (s : unitInterval) :
    H.gluedPaths sq (r x) s = r (H.paths x s) :=
  congrArg (fun p : C(unitInterval, P) ↦ p s) (ConcreteCategory.congr_hom
    (sq.inl_desc (H.pathsLeft (r := r)) (pathsRight b) _) x)

/-- The glued paths fix the old space. -/
theorem gluedPaths_right (x : D) (s : unitInterval) :
    H.gluedPaths sq (b x) s = b x :=
  congrArg (fun p : C(unitInterval, P) ↦ p s) (ConcreteCategory.congr_hom
    (sq.inr_desc (H.pathsLeft (r := r)) (pathsRight b) _) x)

/-- A pushout of a strong deformation retract is a strong deformation retract. -/
def pushout : StrongDeformation b := by
  have w : t ≫ H.p ≫ l = l ≫ 𝟙 D := by
    rw [← Category.assoc, H.retract, Category.id_comp, Category.comp_id]
  let p := sq.desc _ _ w
  have e : b ≫ p = 𝟙 D := sq.inr_desc _ _ _
  refine ⟨p, e, H.gluedPaths sq, ?_, ?_, H.gluedPaths_right sq⟩
  · intro z
    obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := Space.cases_point sq z
    · have h : p (r x) = l (H.p x) := ConcreteCategory.congr_hom (sq.inl_desc _ _ w) x
      rw [gluedPaths_left, H.zero, h]
      exact ConcreteCategory.congr_hom sq.w _
    · rw [gluedPaths_right, show p (b x) = x from ConcreteCategory.congr_hom e x]
  · intro z
    obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := Space.cases_point sq z
    · rw [gluedPaths_left, H.one]
    · rw [gluedPaths_right]

end StrongDeformation

end EtaleHomotopy.Excision
