/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Covering.Equivalence

/-!
# Testing integral equivalences in slices

Maps after pullback along any covering suffice to test the property,
since choosing the identity structure map on the target recovers the
original pullback up to a canonical isomorphism. A commuting square may
likewise be placed over any map out of its final vertex.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe u

namespace EtaleHomotopy.CartesianCover

open Excision

variable {A B D P Q Z : SSet.{u}}

/-- Regard a morphism over a given simplicial set as an arrow in the slice. -/
def overMap (f : A ⟶ B) (x : A ⟶ Z) (y : B ⟶ Z) (e : f ≫ y = x) :
    Over.mk x ⟶ Over.mk y := Over.homMk f e

/-- Pulling back along a covering preserves monomorphisms in the slice. -/
theorem mono_baseChange (p : Q ⟶ Z) (f : A ⟶ B) [Mono f] (x : A ⟶ Z)
    (y : B ⟶ Z) (e : f ≫ y = x) : Mono ((baseChange p).map (overMap f x y e)) :=
  (projection_cartesian p (overMap f x y e)).mono_fst_of_mono (inferInstanceAs (Mono f))

/-- It suffices to test one canonical map for each covering. -/
theorem IntegralEquivalence.of_slice (f : A ⟶ B)
    (h : ∀ ⦃Q : SSet.{u}⦄ ⦃p : Q ⟶ B⦄, CartesianCover p →
      QuasiIso (integralChains.map
        ((baseChange p).map (overMap f (f ≫ 𝟙 B) (𝟙 B) rfl)))) :
    IntegralEquivalence f := by
  intro Q P p hp i q sq
  let a := overMap f (f ≫ 𝟙 B) (𝟙 B) rfl
  let j : (baseChange p).obj (Over.mk (𝟙 B)) ⟶ Q :=
    ((Over.pullback p).obj (Over.mk (𝟙 B))).hom
  have s := projection_square p (Over.mk (𝟙 B))
  have : IsIso j := s.isIso_fst_of_isIso (inferInstanceAs (IsIso (𝟙 B)))
  have t := (projection_cartesian p a).paste_horiz s
  change IsPullback ((baseChange p).map a ≫ j) _ _ (f ≫ 𝟙 B) at t
  have sq' : IsPullback i q p (f ≫ 𝟙 B) := by rw [Category.comp_id]; exact sq
  refine change_pullback t sq' ?_
  have : QuasiIso (integralChains.map ((baseChange p).map a)) := h hp
  rw [Functor.map_comp]
  infer_instance

variable {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ P} {b : D ⟶ P}

/-- Place a square over an arbitrary map out of its final vertex. -/
theorem overSquare (s : CommSq t l r b) (u : P ⟶ Z) :
    CommSq (overMap t (t ≫ r ≫ u) (r ≫ u) rfl)
      (overMap l (t ≫ r ≫ u) (b ≫ u) (by rw [← Category.assoc, ← s.w, Category.assoc]))
      (overMap r (r ≫ u) u rfl) (overMap b (b ≫ u) u rfl) :=
  ⟨Over.OverMorphism.ext s.w⟩

/-- The induced square in the slice is a pushout if the original square is. -/
theorem overPushout (s : IsPushout t l r b) (u : P ⟶ Z) :
    IsPushout (overMap t (t ≫ r ≫ u) (r ≫ u) rfl)
      (overMap l (t ≫ r ≫ u) (b ≫ u) (by rw [← Category.assoc, ← s.w, Category.assoc]))
      (overMap r (r ≫ u) u rfl) (overMap b (b ≫ u) u rfl) :=
  IsPushout.of_map_of_faithful (Over.forget Z) s

/-- The square satisfies integral excision after arbitrary pullback to a covering. -/
def CoverExcision (s : CommSq t l r b) : Prop :=
  ∀ ⦃Q Z : SSet.{u}⦄ ⦃p : Q ⟶ Z⦄, CartesianCover p →
    ∀ (u : P ⟶ Z), IntegralExcision ((overSquare s u).map (baseChange p))

end EtaleHomotopy.CartesianCover
