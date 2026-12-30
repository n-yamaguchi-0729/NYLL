/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.SimplexChains
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Simplices of operators into the diagonal and into a row

At an object of the indexing category, the diagram of operators into
the diagonal is a product of standard simplices. For a row it is a
constant set times a standard simplex. These products admit extra
degeneracies after augmentation, so they have no positive homology.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Bisimplicial

open SimplicialObject.Augmented

/-- The common indexing category of two simplicial directions. -/
abbrev Index := SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ

/-- The simplicial set of operators from a fixed object into a diagram. -/
abbrev operators {J : Type} [SmallCategory J] (D : SimplicialObject J) (j : J) : SSet.{0} :=
  D ⋙ coyoneda.obj (op j)

variable (A B : SSet.Augmented.{0})

/-- Pointwise product, including the degree of the augmentation. -/
def augmentedProduct : SSet.Augmented.{0} where
  left :=
    { obj n := A.left.obj n × B.left.obj n
      map f := ↾fun x ↦ (A.left.map f x.1, B.left.map f x.2)
      map_id n := by rw [A.left.map_id, B.left.map_id]; rfl
      map_comp f g := by rw [A.left.map_comp, B.left.map_comp]; rfl }
  right := A.right × B.right
  hom :=
    { app n := ↾fun x ↦ (A.hom.app n x.1, B.hom.app n x.2)
      naturality := by
        intro n m f
        apply ConcreteCategory.hom_ext
        intro x
        refine Prod.ext ?_ ?_
        · exact ConcreteCategory.congr_hom (A.hom.naturality f) x.1
        · exact ConcreteCategory.congr_hom (B.hom.naturality f) x.2 }

variable {A B}

/-- Extra degeneracies of both factors provide an extra degeneracy on their product. -/
def productContraction (a : ExtraDegeneracy A) (b : ExtraDegeneracy B) :
    ExtraDegeneracy (augmentedProduct A B) where
  s' := ↾fun x ↦ (a.s' x.1, b.s' x.2)
  s n := ↾fun x ↦ (a.s n x.1, b.s n x.2)
  s'_comp_ε := by
    apply ConcreteCategory.hom_ext
    intro x
    refine Prod.ext ?_ ?_
    · exact ConcreteCategory.congr_hom a.s'_comp_ε x.1
    · exact ConcreteCategory.congr_hom b.s'_comp_ε x.2
  s₀_comp_δ₁ := by
    apply ConcreteCategory.hom_ext
    intro x
    refine Prod.ext ?_ ?_
    · exact ConcreteCategory.congr_hom a.s₀_comp_δ₁ x.1
    · exact ConcreteCategory.congr_hom b.s₀_comp_δ₁ x.2
  s_comp_δ₀ n := by
    apply ConcreteCategory.hom_ext
    intro x
    refine Prod.ext ?_ ?_
    · exact ConcreteCategory.congr_hom (a.s_comp_δ₀ n) x.1
    · exact ConcreteCategory.congr_hom (b.s_comp_δ₀ n) x.2
  s_comp_δ n i := by
    apply ConcreteCategory.hom_ext
    intro x
    refine Prod.ext ?_ ?_
    · exact ConcreteCategory.congr_hom (a.s_comp_δ n i) x.1
    · exact ConcreteCategory.congr_hom (b.s_comp_δ n i) x.2
  s_comp_σ n i := by
    apply ConcreteCategory.hom_ext
    intro x
    refine Prod.ext ?_ ?_
    · exact ConcreteCategory.congr_hom (a.s_comp_σ n i) x.1
    · exact ConcreteCategory.congr_hom (b.s_comp_σ n i) x.2

variable (R : Ab.{u + 1}) (n : ℕ)

theorem exactAt_product {K : SSet.{0}} (e : K ≅ (augmentedProduct A B).left)
    (a : ExtraDegeneracy A) (b : ExtraDegeneracy B) :
    (K.chainComplex R).ExactAt (n + 1) := by
  let h := ((productContraction a b).map (sigmaConst.obj R)).homotopyEquiv
  let L := (SSet.chainComplexFunctor.{0} Ab.{u + 1}).obj R
  have ht : (SSet.chainComplex (augmentedProduct A B).left R).ExactAt (n + 1) :=
    (quasiIsoAt_iff_exactAt' h.hom (n + 1)
      (ChainComplex.exactAt_succ_single_obj _ _)).mp inferInstance
  exact (quasiIsoAt_iff_exactAt' (L.map e.hom) (n + 1) ht).mp inferInstance

end EtaleHomotopy.Bisimplicial
