/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.MarkedOpen
public import Nyll.EtaleHomotopy.Relative.MarkedDegree
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Coproduct

/-!
# Refinement inside a prescribed pointed neighborhood

An arbitrary pointed étale neighborhood of a simplex need not cover the
whole level. Adjoin the identity as a second summand and prescribe the
lift of the marking on the first. Its connected component remains there.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

/-- The left summand of a binary disjoint union is open and closed. -/
theorem isClopen_range_inl (A B : Scheme.{u}) :
    IsClopen (Set.range (coprod.inl : A ⟶ A ⨿ B)) := by
  refine ⟨?_, (coprod.inl : A ⟶ A ⨿ B).isOpenEmbedding.isOpen_range⟩
  rw [(isCompl_range_inl_inr A B).eq_compl]
  exact (coprod.inr : B ⟶ A ⨿ B).isOpenEmbedding.isOpen_range.isClosed_compl

namespace SpecialHypercover

variable {X T A : Scheme.{u}} {x : T ⟶ X} [IsLocallyNoetherian X]
  (t : T) (U : SpecialHypercover x) {n : ℕ}

/-- The distinguished simplex, valued in its connected component. -/
def markedLift [PreconnectedSpace T] (n : ℕ) : T ⟶ (U.markedOpen t n : Scheme.{u}) :=
  have := LocallyOfFiniteType.isLocallyNoetherian (U.cover.π n trivial)
  liftToComponent (U.markedSimplex n) _ ⟨t, rfl⟩

@[reassoc]
theorem markedLift_ι [PreconnectedSpace T] (n : ℕ) :
    U.markedLift t n ≫ (U.markedOpen t n).ι = U.markedSimplex n :=
  have := LocallyOfFiniteType.isLocallyNoetherian (U.cover.π n trivial)
  liftToComponent_ι (U.markedSimplex n) (U.markedSimplex n t) ⟨t, rfl⟩

variable [PreconnectedSpace T] (p : A ⟶ U.cover.obj n trivial) [Etale p]
  (z : T ⟶ A) (h : z ≫ p = U.markedSimplex n)

include h in
/-- Refine so the marked component in a chosen degree factors through the
given pointed étale neighborhood, preserving the prescribed lift. -/
theorem exists_marked_refinement :
    ∃ (V : SpecialHypercover x) (a : V ⟶ U) (q : (V.markedOpen t n : Scheme.{u}) ⟶ A),
      q ≫ p = (V.markedOpen t n).ι ≫ a.map.down.app n trivial ∧ V.markedLift t n ≫ q = z := by
  let B := U.cover.obj n trivial
  let k : A ⨿ B ⟶ B := coprod.desc p (𝟙 _)
  have hk : Etale k := etale_coprod _ _ inferInstance inferInstance
  have hs : Surjective k := by
    constructor
    intro b
    exact ⟨(coprod.inr : B ⟶ A ⨿ B) b,
      congrArg (fun f : B ⟶ B => f b) (coprod.inr_desc p (𝟙 B))⟩
  obtain ⟨V, a, b, hb, hz⟩ := U.exists_refinement_at (n := n) k (z ≫ coprod.inl)
    ((Category.assoc _ _ _).trans ((congrArg (z ≫ ·) (coprod.inl_desc p (𝟙 B))).trans h))
  let r := (V.markedOpen t n).ι ≫ b
  have hr : Set.range r ⊆ Set.range (coprod.inl : A ⟶ A ⨿ B) := by
    have hrz : V.markedLift t n ≫ r = z ≫ coprod.inl := by
      unfold r
      rw [markedLift_ι_assoc, hz]
    have hm : r (V.markedLift t n t) ∈ Set.range (coprod.inl : A ⟶ A ⨿ B) :=
      ⟨z t, congrArg (fun f : T ⟶ A ⨿ B => f t) hrz.symm⟩
    exact ((isPreconnected_range r.continuous).subset_connectedComponent
      ⟨V.markedLift t n t, rfl⟩).trans ((isClopen_range_inl A B).connectedComponent_subset hm)
  let q := IsOpenImmersion.lift (coprod.inl : A ⟶ A ⨿ B) r hr
  have hq : q ≫ coprod.inl = r := IsOpenImmersion.lift_fac _ _ _
  refine ⟨V, a, q, ?_, ?_⟩
  · have e : coprod.inl ≫ k = p := coprod.inl_desc _ _
    rw [← e, ← Category.assoc, hq]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hb)
  · apply (cancel_mono (coprod.inl : A ⟶ A ⨿ B)).mp
    rw [Category.assoc, hq]
    exact (markedLift_ι_assoc _ _ _ _).trans hz

end SpecialHypercover

end EtaleHomotopy
