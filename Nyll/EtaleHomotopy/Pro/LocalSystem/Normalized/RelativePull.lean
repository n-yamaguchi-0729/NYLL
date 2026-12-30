/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.Relative

/-!
# Pulling back relative cochains

A commutative square induces a cochain map on the two kernel complexes.
All coefficients come from the ambient target. On the subspaces the
pullback incorporates the equality supplied by the square.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace EtaleHomotopy.LocalSystem

variable {A X A' X' A'' X'' : SSet.{u}} (L : LocalSystem X Ab.{u})
  {i : A ⟶ X} {i' : A' ⟶ X'} {i'' : A'' ⟶ X''}
  {a : A' ⟶ A} {b : X' ⟶ X} {a' : A'' ⟶ A'} {b' : X'' ⟶ X'}
  (s : CommSq a i' i b)

/-- Pull back from the base, then along one side of a triangle. -/
theorem pull_pullAlong {q : A' ⟶ X} (a : A' ⟶ A) (e : a ≫ i = q) :
    L.pull i ≫ L.pullAlong a e = L.pull q := by
  subst q
  exact (L.pull_comp a i).symm

@[reassoc]
theorem restrictNormalized_square :
    L.restrictNormalized b ≫ (L.pullback b).restrictNormalized i' =
      L.restrictNormalized i ≫ normalizedCochainsMap (L.pullAlong a s.w) := by
  change normalizedCochainsMap (L.pull b ≫ (L.pullback b).pull i') =
    normalizedCochainsMap (L.pull i ≫ L.pullAlong a s.w)
  rw [← L.pull_comp, L.pull_pullAlong]
  rfl

/-- Pullback of relative cochains under a map of pairs. -/
def relativePull : L.relativeCochains i ⟶ (L.pullback b).relativeCochains i' where
  f n := AddCommGrpCat.ofHom
    ((((L.restrictNormalized b).f n).hom.comp (L.relativeGroup i n).subtype).codRestrict
      ((L.pullback b).relativeGroup i' n) fun v ↦ by
        have t := congrArg (fun k ↦ k.f n) (L.restrictNormalized_square s)
        exact (ConcreteCategory.congr_hom t v.val).trans
          ((congrArg ((normalizedCochainsMap (L.pullAlong a s.w)).f n) v.property).trans
            (map_zero _)))
  comm' n m _ := ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext
    (ConcreteCategory.congr_hom ((L.restrictNormalized b).comm n m) v.val)

@[reassoc]
theorem relativePull_ι :
    L.relativePull s ≫ (L.pullback b).relativeι i' = L.relativeι i ≫ L.restrictNormalized b := rfl

/-- The map of short complexes for a map of pairs. -/
def relativeSequencePull : L.relativeSequence i ⟶ (L.pullback b).relativeSequence i' :=
  ShortComplex.homMk (L.relativePull s) (L.restrictNormalized b)
    (normalizedCochainsMap (L.pullAlong a s.w)) (L.relativePull_ι s)
    (L.restrictNormalized_square s)

/-- The map on relative cohomology induced by a commutative square. -/
def relativeCohomologyPull (n : ℕ) :
    L.relativeCohomology i n ⟶ (L.pullback b).relativeCohomology i' n :=
  HomologicalComplex.homologyMap (L.relativePull s) n

variable (t : CommSq a' i'' i' b')

theorem relativePull_comp :
    L.relativePull (t.horiz_comp s) =
      L.relativePull s ≫ (L.pullback b).relativePull t := by
  apply HomologicalComplex.Hom.ext
  funext n
  refine ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext ?_
  change (normalizedCochainsMap (L.pull (b' ≫ b))).f n v.val =
    (normalizedCochainsMap (L.pull b ≫ (L.pullback b).pull b')).f n v.val
  rw [L.pull_comp]
  rfl

@[reassoc]
theorem relativeCohomologyPull_comp (n : ℕ) :
    L.relativeCohomologyPull (t.horiz_comp s) n =
      L.relativeCohomologyPull s n ≫ (L.pullback b).relativeCohomologyPull t n :=
  (congrArg (fun f ↦ HomologicalComplex.homologyMap f n) (L.relativePull_comp s t)).trans
    (HomologicalComplex.homologyMap_comp _ _ _)

end EtaleHomotopy.LocalSystem
