/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Nyll.EtaleHomotopy.Descent.RefinementComplex
public import StacksFrontier.CategoryTheory.Abelian.DeltaFunctor.FilteredColimit
public import StacksFrontier.CategoryTheory.Abelian.DeltaFunctor.MapExact

/-!
# The long exact sequence after refinement

The connecting maps form a δ-functor with values in diagrams on the
quotient category. Taking an exact colimit gives a δ-functor on the
coefficient category.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace EtaleHomotopy.RefinementComplex

open HomologicalComplex

variable {I : Type*} [SmallCategory I] {r : HomRel I}
  {A : Type*} [Category* A] [Abelian A] {B : Type*} [Category* B] [Abelian B]
  (K : RefinementComplex r A B)

/-- The long exact sequence, as a sequence of diagrams on the category
of refinements modulo the given relation. -/
def diagramDelta : DeltaFunctor A ((CategoryTheory.Quotient r)ᵒᵖ ⥤ B) where
  functor := K.cohomologyFunctor
  δ hS n := K.δ n hS
  map_g_δ hS n := by
    apply NatTrans.ext
    funext U
    exact (K.exact hS (op U.unop.as)).comp_δ n (n + 1) rfl
  δ_map_f hS n := by
    apply NatTrans.ext
    funext U
    exact (K.exact hS (op U.unop.as)).δ_comp n (n + 1) rfl
  mono_map_f {S} hS := by
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro U
    have := (K.exact hS (op U.unop.as)).mono_f
    exact mono_homologyMap_of_mono_of_not_rel
      (S.map (K.functor ⋙ (evaluation _ _).obj (op U.unop.as))).f 0
      (fun _ h ↦ Nat.succ_ne_zero _ h)
  exact_map hS n := ShortComplex.exact_of_exact_evaluation _ fun U ↦
    (K.exact hS (op U.unop.as)).homology_exact₂ n
  exact_δ₁ hS n := ShortComplex.exact_of_exact_evaluation _ fun U ↦
    (K.exact hS (op U.unop.as)).homology_exact₃ n (n + 1) rfl
  exact_δ₂ hS n := ShortComplex.exact_of_exact_evaluation _ fun U ↦
    (K.exact hS (op U.unop.as)).homology_exact₁ n (n + 1) rfl
  δ_naturality hS hT φ n := K.δ_naturality n hS hT φ

/-- Pass the long exact sequence through the colimit over refinements. -/
def colimitDelta [HasColimitsOfShape (CategoryTheory.Quotient r)ᵒᵖ B]
    [HasExactColimitsOfShape (CategoryTheory.Quotient r)ᵒᵖ B] : DeltaFunctor A B := by
  have : (colim (J := (CategoryTheory.Quotient r)ᵒᵖ) (C := B)).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact K.diagramDelta.mapExact colim

end EtaleHomotopy.RefinementComplex
