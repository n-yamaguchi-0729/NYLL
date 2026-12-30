/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Covering.Cylinder

/-!
# Lifts of null-homotopic simplicial maps

A null-homotopy transports any constant lift to a lift of the given
map. Lifting one vertical edge backwards prescribes the value at any
chosen vertex. Cartesianness then prescribes the lift on a whole simplex.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.CartesianCover

variable {A B C D : SSet.{u}} {p : A ⟶ B}

/-- Whisker a simplicial homotopy on both sides. -/
def whisker {f g : C ⟶ D} (i : A ⟶ C) (H : SSet.Homotopy f g) (r : D ⟶ B) :
    SSet.Homotopy (i ≫ f ≫ r) (i ≫ g ≫ r) where
  h := i ▷ Δ[1] ≫ H.h ≫ r
  h₀ := by
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, H.h₀_assoc]
    rfl
  h₁ := by
    rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, H.h₁_assoc]
    rfl
  rel := by
    refine SSet.hom_ext fun j ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    exact False.elim z.1.property

private theorem const_zero (x : C _⦋0⦌) (y : A _⦋0⦌) :
    (SSet.const y).app _ x = y := by
  have e : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 _ := by
    apply Quiver.Hom.unop_inj
    ext k
    fin_cases k
    rfl
  change A.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [e, A.map_id]
  rfl

variable (hp : CartesianCover p) {f : C ⟶ B} {b : B _⦋0⦌}
  (H : SSet.Homotopy (SSet.const b) f)

include hp H

/-- A null-homotopic map admits a lift with a specified value at a vertex. -/
theorem lift_null_vertex (x : C _⦋0⦌) (y : A _⦋0⦌) (h : p.app _ y = f.app _ x) :
    ∃ g : C ⟶ A, g ≫ p = f ∧ g.app _ x = y := by
  let K := H.toSimplicialObjectHomotopy
  let e := SSet.Edge.ofSimplicialObjectHomotopy K x
  obtain ⟨z, hz⟩ := hp.exists_track_reverse (e := e.edge) (h.trans e.tgt_eq.symm)
  have eq : p.app _ z = b := hz.src.trans (e.src_eq.trans (const_zero x b))
  have w : (SSet.const z : C ⟶ A) ≫ p = SSet.const b := by rw [SSet.const_comp, eq]
  obtain ⟨g, hg, h'⟩ := hp.transport K w
  have ex := h' x
  rw [const_zero] at ex
  exact ⟨g, hg, hp.unique_tgt ex hz⟩

/-- Prescribe a lift on one simplex of any dimension. -/
theorem lift_null {n : ℕ} (x : C _⦋n⦌) (y : A _⦋n⦌) (h : p.app _ y = f.app _ x) :
    ∃ g : C ⟶ A, g ≫ p = f ∧ g.app _ x = y := by
  let a := (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op
  obtain ⟨g, hg, e⟩ := hp.lift_null_vertex H (C.map a x) (A.map a y) (by
    rw [p.naturality_apply, f.naturality_apply, h])
  exact ⟨g, hg, hp.ext a ((ConcreteCategory.congr_hom (NatTrans.congr_app hg _) x).trans h.symm)
    ((g.naturality_apply a x).symm.trans e)⟩

end EtaleHomotopy.CartesianCover
