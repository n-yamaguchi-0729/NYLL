/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.NonsingularColimit
public import Mathlib.AlgebraicTopology.SimplicialSet.Dimension

/-!
# Assembling maps on nondegenerate simplices

We use the expression of a nonsingular simplicial set as the colimit of its
nondegenerate simplices. This gives both the realization of matching families
as boundary maps and finite diagrams for the schemes of paths.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace Cells

variable {K M : SSet.{u}} [K.Nonsingular]
  (d : ∀ x : K.N, M _⦋x.dim⦌)
  (hd : ∀ {x y : K.N} (h : x ≤ y), M.map (SSet.N.monoOfLE h).op (d y) = d x)

/-- The cocone for a compatible family of simplices. -/
def cocone : Cocone K.functorN' where
  pt := M
  ι :=
    { app := fun x => SSet.yonedaEquiv.symm (d x)
      naturality := fun x y f => by
        change SSet.stdSimplex.map (SSet.N.monoOfLE (leOfHom f)) ≫ SSet.yonedaEquiv.symm (d y) =
          SSet.yonedaEquiv.symm (d x) ≫ 𝟙 M
        rw [Category.comp_id, ← SSet.yonedaEquiv_symm_map, hd] }

/-- The simplicial map obtained from the family. -/
def assemble : K ⟶ M := K.isColimitCoconeN'.desc (cocone d hd)

/-- The map obtained by assembly realizes each of the prescribed simplices. -/
theorem assemble_app (x : K.N) : (assemble d hd).app (op ⦋x.dim⦌) x.simplex = d x := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp]
  exact K.isColimitCoconeN'.fac (cocone d hd) x

/-- Simplicial maps from a nonsingular simplicial set agree if they agree on all
nondegenerate simplices. -/
theorem hom_ext {f g : K ⟶ M}
    (h : ∀ x : K.N, f.app (op ⦋x.dim⦌) x.simplex = g.app (op ⦋x.dim⦌) x.simplex) : f = g := by
  apply K.isColimitCoconeN'.hom_ext
  intro x
  change SSet.yonedaEquiv.symm x.simplex ≫ f = SSet.yonedaEquiv.symm x.simplex ≫ g
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h]

variable {n : ℕ} [K.HasDimensionLT n]
  (t : ∀ m, m < n → K _⦋m⦌ → M _⦋m⦌)
  (ht : ∀ {l m : ℕ} (a : ⦋l⦌ ⟶ ⦋m⦌) (hl : l < n) (hm : m < n) (x : K _⦋m⦌),
    M.map a.op (t m hm x) = t l hl (K.map a.op x))

/-- A compatible family on the degrees below the dimension bound defines a map. -/
def ofTruncation : K ⟶ M :=
  assemble (fun x => t x.dim (K.dim_lt_of_nonDegenerate ⟨x.simplex, x.nonDegenerate⟩ n) x.simplex)
    (fun {x y} h => by rw [ht, SSet.N.map_monoOfLE])

/-- The map assembled from a truncation agrees with every supplied value, including
values on degenerate simplices. -/
theorem ofTruncation_app (m : ℕ) (hm : m < n) (x : K _⦋m⦌) :
    (ofTruncation t ht).app (op ⦋m⦌) x = t m hm x := by
  obtain ⟨l, a, _, y, rfl⟩ := K.exists_nonDegenerate x
  let z := SSet.N.mk y.val y.property
  have hz : (ofTruncation t ht).app (op ⦋l⦌) y.val =
      t l (K.dim_lt_of_nonDegenerate y n) y.val :=
    assemble_app _ _ z
  have h := ConcreteCategory.congr_hom ((ofTruncation t ht).naturality a.op) y.val
  rw [types_comp_apply, types_comp_apply, hz, ht a hm] at h
  exact h

end Cells

end EtaleHomotopy
