/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.RefinementDelta
public import Nyll.EtaleHomotopy.Descent.RefinementRestriction
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Reindexing the δ-functor on hypercover cohomology

The natural map from the colimit over a chosen collection of refinements
to the full colimit is a morphism of δ-functors. The same holds after
restriction to sheaves when both collections lift cochains.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace EtaleHomotopy

namespace RefinementComplex

variable {I J : Type u} [SmallCategory I] [SmallCategory J] [IsCofiltered J]
  {r : HomRel I} {A : Type*} [Category* A] [Abelian A]
  (K : RefinementComplex r A Ab.{u}) (a : J ⥤ CategoryTheory.Quotient r)

/-- Cohomology as a δ-functor after restricting the indexing diagram. -/
def reindexedDelta : DeltaFunctor A Ab.{u} := by
  have : (colim (J := Jᵒᵖ) (C := Ab.{u})).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact (K.diagramDelta.mapExact ((Functor.whiskeringLeft _ _ _).obj a.op)).mapExact colim

variable [IsCofiltered (CategoryTheory.Quotient r)]

/-- Reindexing gives the canonical comparison map on filtered colimits,
compatible with every connecting homomorphism. -/
def reindexMap : K.reindexedDelta a ⟶ K.colimitDelta where
  app n :=
    { app F := colimit.pre (K.cohomology n F) a.op
      naturality _ _ f := (colimit.pre_map (K.cohomologyMap n f) a.op).symm }
  comm hS n := colimit.pre_map (K.δ n hS) a.op

/-- The comparison sends the class at a chosen index to the same class
at its image in the full refinement category. -/
@[reassoc]
theorem ι_reindexMap (n : ℕ) (F : A) (j : J) :
    colimit.ι (a.op ⋙ K.cohomology n F) (op j) ≫ ((K.reindexMap a).app n).app F =
      colimit.ι (K.cohomology n F) (op (a.obj j)) :=
  colimit.ι_pre _ _ _

end RefinementComplex

namespace RefinementDescent.Vanishes

variable {C : Type*} [Category* C] [Abelian C] {A : Type*} [Category* A] [Abelian A]
  {B : Type*} [Category* B] [Abelian B] {i : C ⥤ A} [i.Additive] [PreservesFiniteLimits i]
  {D E : DeltaFunctor A B} (h : Vanishes i D) (k : Vanishes i E)

/-- A morphism of δ-functors restricts to a morphism on sheaves. -/
def restrictMap (θ : D ⟶ E) : h.restrict ⟶ k.restrict where
  app n := Functor.whiskerLeft i (θ.app n)
  comm {S} hS n := by
    change (θ.app n).app (i.obj S.X₃) ≫ k.δ hS n =
      h.δ hS n ≫ (θ.app (n + 1)).app (i.obj S.X₁)
    have := h.isIso_comparison hS n
    apply (cancel_epi ((D.functor n).map (comparison i S))).mp
    rw [h.comparison_δ_assoc, ← Category.assoc, NatTrans.naturality, Category.assoc,
      k.comparison_δ]
    exact θ.comm (shortExact_cokernel i hS) n

end RefinementDescent.Vanishes

end EtaleHomotopy
