/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.CellLifting
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Relative skeleta of graph presentations

The stage indexed by zero is the source itself. At every stage
the realization of the source inclusion factors through the skeleton.
-/

@[expose] public section

noncomputable section

open CategoryTheory SSet
open scoped Simplicial

universe w t u

namespace EtaleHomotopy.Whitehead

/-- The map from the given subspace into its relative skeleton. -/
def intoSkeleton {A B : SSet.{u}} (i : A ⟶ B) (n : ℕ) :
    A ⟶ (skeletonOfMono i n : SSet.{u}) :=
  Subcomplex.lift i le_sup_left

variable {A B : SSet.{u}} (i : A ⟶ B)

instance [Mono i] : IsIso (intoSkeleton i 0) := by
  change IsIso (Subcomplex.toRange i ≫ (Subcomplex.eqToIso (skeletonOfMono_zero i).symm).hom)
  infer_instance

@[reassoc]
theorem intoSkeleton_ι (n : ℕ) : intoSkeleton i n ≫ (skeletonOfMono i n).ι = i :=
  Subcomplex.lift_ι _ _

@[reassoc]
theorem intoSkeleton_next (n : ℕ) :
    intoSkeleton i n ≫ relativeCellComplexOfMono.r i n = intoSkeleton i (n + 1) :=
  rfl

namespace Stage

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}} {f : P ⟶ Q}
  {s r : Stage f}

namespace Refinement

/-- Lift the source transition over a whole relative skeleton while keeping
track of an ambient homotopy fixed on the source. -/
def Lifts (d : Refinement s r) (n : ℕ) : Prop :=
  ∃ (c : |(skeletonOfMono s.inc.right n : SSet)| ⟶ |r.X.right|)
    (b : |s.B.right| ⟶ |r.B.right|),
    SSet.toTop.map (intoSkeleton s.inc.right n) ≫ c = d.source ∧
    SSet.toTop.map (skeletonOfMono s.inc.right n).ι ≫ b = c ≫ r.inclusion ∧
    b.hom.HomotopicRel d.target.hom (Set.range s.inclusion)

theorem lifts_zero (d : Refinement s r) : d.Lifts 0 := by
  let a := SSet.toTop.map (intoSkeleton s.inc.right 0)
  refine ⟨inv a ≫ d.source, d.target, IsIso.hom_inv_id_assoc a _, ?_,
    ContinuousMap.HomotopicRel.refl _⟩
  apply (cancel_epi a).mp
  rw [← Category.assoc, ← Category.assoc a (inv a ≫ d.source), IsIso.hom_inv_id_assoc]
  dsimp only [a]
  rw [← SSet.toTop.map_comp, intoSkeleton_ι]
  exact d.realize

end Refinement

end Stage

end EtaleHomotopy.Whitehead
