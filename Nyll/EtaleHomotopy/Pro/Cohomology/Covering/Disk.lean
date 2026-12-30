/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Covering.Null
public import Nyll.EtaleHomotopy.Pro.Cohomology.RealizationSimplex
public import Nyll.EtaleHomotopy.Pro.Cohomology.RealizationComponents
public import Nyll.EtaleHomotopy.Pro.Cohomology.Subdivision.Evaluation

/-!
# Lifting singular simplices as maps from singular standard simplices

A simplex of a covering of a singular set determines a map out of the
entire singular set of its parameter simplex. Existence uses contraction
of the parameter simplex, and uniqueness follows from connectedness.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.CartesianCover

open Subdivision

/-- The topological standard simplex, in the universe of the singular set. -/
abbrev disk (n : ℕ) : TopCat.{u} := SimplexCategory.toTop.obj ⦋n⦌

/-- The singular set of a topological standard simplex. -/
abbrev singularDisk (n : ℕ) : SSet.{u} := TopCat.toSSet.obj (disk n)

/-- The universal singular simplex of its own parameter space. -/
def universal (n : ℕ) : singularDisk.{u} n _⦋n⦌ := ⟨𝟙 _⟩

variable {A : SSet.{u}} {X : TopCat.{u}} {p : A ⟶ TopCat.toSSet.obj X}
  {n : ℕ}

/-- The map associated to a singular simplex. -/
def evaluate (x : TopCat.toSSet.obj X _⦋n⦌) : singularDisk n ⟶ TopCat.toSSet.obj X :=
  TopCat.toSSet.map x.down

/-- Evaluating the universal simplex recovers the original one. -/
theorem evaluate_universal (x : TopCat.toSSet.obj X _⦋n⦌) :
    (evaluate x).app _ (universal n) = x := rfl

private theorem null_evaluate (x : TopCat.toSSet.obj X _⦋n⦌) :
    ∃ b, Nonempty (SSet.Homotopy (SSet.const b) (evaluate x)) := by
  let T := SSet.toTop ⋙ TopCat.toSSet
  let i : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  let r := SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})
  let e : T.obj (Δ[n] : SSet.{u}) ≅ singularDisk n :=
    TopCat.toSSet.mapIso (SSet.toTopSimplex.app ⦋n⦌)
  have h : SSet.Homotopy (T.map r ≫ T.map i) (𝟙 (T.obj (Δ[n] : SSet.{u}))) := by
    rw [← T.map_comp, ← T.map_id]
    exact (realizeSimplicialHomotopy (standardSimplexContraction n)).toSSet
  let z := (sSetTopAdj.unit.app (Δ[0] : SSet.{u})).app _ (SSet.stdSimplex.obj₀Equiv.symm 0)
  have eq : T.map r = SSet.const z := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_
    exact (TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _)
  have H := whisker e.inv h (e.hom ≫ evaluate x)
  rw [eq, SSet.const_comp, SSet.const_comp, SSet.comp_const, Category.id_comp,
    e.inv_hom_id_assoc] at H
  exact ⟨_, ⟨H⟩⟩

variable (hp : CartesianCover p)

include hp

/-- A lifted singular simplex extends to a map on its entire parameter space. -/
theorem exists_disk_lift (x : A _⦋n⦌) :
    ∃ g : singularDisk n ⟶ A, g ≫ p = evaluate (p.app _ x) ∧ g.app _ (universal n) = x := by
  obtain ⟨_, ⟨H⟩⟩ := null_evaluate (p.app _ x)
  exact hp.lift_null H _ _ (evaluate_universal _).symm

/-- The value on the universal simplex determines the lift. -/
theorem disk_ext {f g : singularDisk n ⟶ A} (e : f ≫ p = g ≫ p)
    (h : f.app _ (universal n) = g.app _ (universal n)) : f = g := by
  have : PathConnectedSpace (disk.{u} n) :=
    (Homeomorph.ulift (X := Simplex n)).symm.pathConnectedSpace
  let a := (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op
  exact hp.map_ext_connected e ((singularDisk n).map a (universal n))
    ((f.naturality_apply a _).trans ((congrArg (A.map a) h).trans (g.naturality_apply a _).symm))

end EtaleHomotopy.CartesianCover
