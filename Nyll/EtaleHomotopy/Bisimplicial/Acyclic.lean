/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Bisimplicial.Exactness
public import Nyll.EtaleHomotopy.Bisimplicial.Contraction
public import Nyll.EtaleHomotopy.Descent.EtaleAcyclic
public import Nyll.EtaleHomotopy.Site.SystemInjective

/-!
# Acyclicity of restrictions of injective sheaves

For a restriction to a simplicial subdiagram, injectivity at each
individual level reduces acyclicity to exactness of the cochains of
sections on whole levels. The latter is tested on the simplicial sets
of operators. This works for both rows and the diagonal.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Bisimplicial

section

variable {J : Type} [SmallCategory J] [∀ i j : J, Finite (i ⟶ j)]
  (X : J ⥤ Scheme.{u}) (D : SimplicialObject J)

/-- Criterion for acyclicity under restriction of injective sheaves. -/
theorem reindex_acyclic_of_operators
    (h : ∀ (R : Ab.{u + 1}) j n, ((operators D j).chainComplex R).ExactAt (n + 1))
    (I : AbelianSheaf X) [Injective I] (n : ℕ) :
    IsZero ((cohomology (D ⋙ X) (n + 1)).obj ((reindexSheaf X D Ab.{u + 1}).obj I)) := by
  have hi : ∀ m, Injective ((restrictSheaf (D ⋙ X) m Ab.{u + 1}).obj
      ((reindexSheaf X D Ab.{u + 1}).obj I)) := injective_reindex_level X _ D I
  refine cohomology_isZero_of_injective_rows _ (fun q ↦ ?_) n
  exact operatorCochains_exactAt D q ((levelSystem X Ab.{u + 1}).obj I)
    (fun R j ↦ h R j q)

end

variable (X : Index ⥤ Scheme.{u}) (I : AbelianSheaf X) [Injective I]

private theorem finite_hom (i j : Index) : Finite (i ⟶ j) :=
  inferInstanceAs (Finite ((i.1 ⟶ j.1) × (i.2 ⟶ j.2)))

/-- The diagonal restriction of any injective abelian sheaf is acyclic. -/
theorem diagonal_acyclic (n : ℕ) :
    IsZero ((cohomology (Functor.diag _ ⋙ X) (n + 1)).obj
      ((reindexSheaf X (Functor.diag _) Ab.{u + 1}).obj I)) := by
  have := finite_hom
  exact reindex_acyclic_of_operators X (Functor.diag _)
    (fun R j q ↦ diagonalOperators_exactAt j R q) I n

/-- The restriction to any row of an injective abelian sheaf is acyclic. -/
theorem row_acyclic (s : SimplexCategoryᵒᵖ) (n : ℕ) :
    IsZero ((cohomology (row s ⋙ X) (n + 1)).obj
      ((reindexSheaf X (row s) Ab.{u + 1}).obj I)) := by
  have := finite_hom
  exact reindex_acyclic_of_operators X (row s)
    (fun R j q ↦ rowOperators_exactAt j R q s) I n

end EtaleHomotopy.Bisimplicial
