/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Nyll.EtaleCohomology.Classical.PullbackCohomology
public import Nyll.EtaleFundamentalGroups.Cohomology.SchemePullback

/-!
# Connecting maps and restriction of constant coefficients

The class of a short exact sequence is functorial for exact inverse image.
Transporting the result along the constant sheaf comparison makes the
connecting maps commute with the restriction used in classical cohomology.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open EtaleFundamentalGroups.Cohomology

namespace EtaleCohomology.Classical

/-- The inverse image of a constant abelian group on the small étale site
is exact on the left, since sheafification is left exact. -/
theorem constantSheaf_preservesFiniteLimits (X : Scheme.{u}) :
    Limits.PreservesFiniteLimits (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  Limits.comp_preservesFiniteLimits (Functor.const _) (presheafToSheaf _ _)

attribute [local instance] constantSheaf_preservesFiniteLimits

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

private theorem pullback_boundary
    {T : ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})}
    (hT : T.ShortExact) (i : ℕ) (x : Sheaf.H.{u} T.X₃ i) :
    etaleAbelianCohomologyPullbackMap f T.X₁ (i + 1) (Sheaf.H.δ hT i (i + 1) rfl x) =
      Sheaf.H.δ (hT.map_of_exact (etaleAbelianPullback f)) i (i + 1) rfl
        (etaleAbelianCohomologyPullbackMap f T.X₃ i x) := by
  let F := etaleAbelianPullback f
  let u := ((etaleAbelianPullbackConstantIso f).app (AddCommGrpCat.of (ULift.{u} ℤ))).inv
  change (Ext.mk₀ u).comp ((x.comp hT.extClass rfl).mapExactFunctor F) (zero_add (i + 1)) =
    ((Ext.mk₀ u).comp (x.mapExactFunctor F) (zero_add i)).comp (hT.map_of_exact F).extClass rfl
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
  exact (Ext.comp_assoc (Ext.mk₀ u) (x.mapExactFunctor F)
    (hT.map_of_exact F).extClass (zero_add i) rfl (congrArg Nat.succ (zero_add i))).symm

/-- A coefficient short exact sequence gives a commutative boundary square
for the cohomological pullback along any scheme morphism. -/
theorem constantCohomologyPullback_boundary {S : ShortComplex AddCommGrpCat.{u}}
    (hS : S.ShortExact) (i : ℕ) :
    (Sheaf.H.δ (hS.map_of_exact (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}))
      i (i + 1) rfl).comp (constantCohomologyPullback f S.X₃ i) =
    (constantCohomologyPullback f S.X₁ (i + 1)).comp
      (Sheaf.H.δ (hS.map_of_exact (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}))
        i (i + 1) rfl) := by
  apply AddMonoidHom.ext
  intro x
  let hX := hS.map_of_exact (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u})
  let hY := hS.map_of_exact (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u})
  let e := etaleAbelianPullbackConstantIso f
  have h := Sheaf.H.δ_naturality i (i + 1) rfl (hX.map_of_exact (etaleAbelianPullback f)) hY
    (S.mapNatTrans e.hom) (etaleAbelianCohomologyPullbackMap f _ i x)
  exact h.trans (congrArg (Sheaf.H.map (e.hom.app S.X₁) (i + 1))
    (pullback_boundary f hX i x).symm)

end EtaleCohomology.Classical
