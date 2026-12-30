/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Configuration.Cartesian

/-!
# Markings vary contravariantly in a cartesian family

The transition squares of a scheme family give restriction maps for
ordered disjoint sections. Their functoriality follows from uniqueness
in the specified pullback squares, independent of chosen pullback models.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves

open CategoryTheory AlgebraicGeometry Configuration

universe u v v' w w' t

variable {D : Type w} [Category.{v} D] {r : D ⥤ Scheme.{u}}

/-- A family indexed by D, with every transition a base change over r. -/
structure Family (r : D ⥤ Scheme.{u}) where
  /-- Total schemes and the maps between them. -/
  total : D ⥤ Scheme.{u}
  /-- Structure maps to the test schemes. -/
  proj : total ⟶ r
  /-- Every transition exhibits the source family as the pullback. -/
  cartesian : ∀ {a b : D} (f : a ⟶ b),
    IsPullback (total.map f) (proj.app a) (proj.app b) (r.map f)

namespace Family

variable (F : Family r) {ι : Type t}

theorem pull_id (a : D) (s : Marked (F.proj.app a) ι) :
    pullMarked (F.cartesian (𝟙 a)) s = s := by
  apply Subtype.ext
  funext j
  ext1
  let t := pullMarked (F.cartesian (𝟙 a)) s
  have h : (t.val j).left ≫ F.total.map (𝟙 a) = r.map (𝟙 a) ≫ (s.val j).left :=
    pullMarked_comp (F.cartesian (𝟙 a)) s j
  rw [F.total.map_id, r.map_id] at h
  exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))

theorem pull_comp {a b c : D} (f : a ⟶ b) (g : b ⟶ c) (s : Marked (F.proj.app c) ι) :
    pullMarked (F.cartesian (f ≫ g)) s =
      pullMarked (F.cartesian f) (pullMarked (F.cartesian g) s) := by
  apply Subtype.ext
  funext j
  ext1
  apply (F.cartesian (f ≫ g)).hom_ext
  · rw [pullMarked_comp, F.total.map_comp, r.map_comp, ← Category.assoc, pullMarked_comp,
      Category.assoc, Category.assoc, pullMarked_comp]
  · exact (Over.w _).trans (Over.w _).symm

/-- The presheaf of all disjoint sections with the given ordered labels. -/
def markings (ι : Type t) : Dᵒᵖ ⥤ Type (max u t) where
  obj a := Marked (F.proj.app a.unop) ι
  map f := ↾fun s => pullMarked (F.cartesian f.unop) s
  map_id a := by
    apply ConcreteCategory.hom_ext
    intro s
    exact F.pull_id a.unop s
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro s
    exact F.pull_comp g.unop f.unop s

variable {E : Type w'} [Category.{v'} E] (y : E ⥤ D)

/-- View the family on a test category over the original index category. -/
def reindex : Family (y ⋙ r) where
  total := y ⋙ F.total
  proj := Functor.whiskerLeft y F.proj
  cartesian f := F.cartesian (y.map f)

theorem markings_reindex (ι : Type t) :
    (F.reindex y).markings ι = y.op ⋙ F.markings ι := rfl

end Family

end Nyll.ModuliOfCurves
