/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.Models

/-!
# Functoriality of approximation on test schemes

A map of tests induces a unique map between the descended values,
because composing with a map into a model determines it. Checking one
target model suffices by common refinement.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w v' w'

namespace Approximation

variable {D : Type w} [Category.{v} D] {E : Type w'} [Category.{v'} E]
  {r : D ⥤ Scheme.{u}} {j : E ⥤ D}

variable {A : Cover (j ⋙ r)} {d e t : D}
  (X : Value A d) (Y : Value A e) (Z : Value A t)
  (f : d ⟶ e) (g : e ⟶ t)

namespace Value

variable (i : StructuredArrow e j)

/-- Lift a transition between two tests using a model of the target. -/
def through : X.obj ⟶ Y.obj :=
  (Y.atModel i).property.lift (X.atModel ((StructuredArrow.map f).obj i)).val
    (X.proj ≫ r.map f) (by
      have h : (X.atModel ((StructuredArrow.map f).obj i)).val ≫ A.proj.app i.right =
          X.proj ≫ r.map (f ≫ i.hom) := (X.atModel _).property.w
      rw [h, r.map_comp, Category.assoc])

theorem through_model :
    through X Y f i ≫ (Y.atModel i).val = (X.atModel ((StructuredArrow.map f).obj i)).val :=
  (Y.atModel i).property.lift_fst _ _ _

theorem through_proj : through X Y f i ≫ Y.proj = X.proj ≫ r.map f :=
  (Y.atModel i).property.lift_snd _ _ _

theorem through_change {i k : StructuredArrow e j} (a : i ⟶ k) :
    through X Y f i = through X Y f k := by
  apply (Y.atModel k).property.hom_ext
  · rw [through_model, ← Y.compatible a, ← Category.assoc, through_model]
    exact X.compatible ((StructuredArrow.map f).map a)
  · rw [through_proj, through_proj]

attribute [local instance] IsCofiltered.nonempty

variable [IsCofiltered (StructuredArrow e j)]

/-- The transition, independent of any specific target model. -/
def along : X.obj ⟶ Y.obj :=
  through X Y f (Classical.arbitrary _)

theorem along_proj : along X Y f ≫ Y.proj = X.proj ≫ r.map f :=
  through_proj _ _ _ _

theorem along_model :
    along X Y f ≫ (Y.atModel i).val = (X.atModel ((StructuredArrow.map f).obj i)).val := by
  let h := Classical.arbitrary (StructuredArrow e j)
  have a : through X Y f h = through X Y f i :=
    (through_change X Y f (IsCofiltered.minToLeft h i)).symm.trans
      (through_change X Y f (IsCofiltered.minToRight h i))
  exact (congrArg (· ≫ (Y.atModel i).val) a).trans (through_model X Y f i)

theorem along_cartesian : IsPullback (along X Y f) X.proj Y.proj (r.map f) := by
  let k := Classical.arbitrary (StructuredArrow e j)
  refine IsPullback.of_right ?_ (along_proj X Y f) (Y.atModel k).property
  rw [along_model, ← r.map_comp]
  exact (X.atModel ((StructuredArrow.map f).obj k)).property

theorem along_id : along Y Y (𝟙 e) = 𝟙 _ := by
  let k := Classical.arbitrary (StructuredArrow e j)
  apply (Y.atModel k).property.hom_ext
  · rw [along_model, Category.id_comp]
    change (Y.atModel (StructuredArrow.mk (𝟙 e ≫ k.hom))).val =
      (Y.atModel (StructuredArrow.mk k.hom)).val
    rw [Category.id_comp]
  · rw [along_proj, r.map_id, Category.comp_id, Category.id_comp]

theorem along_comp [IsCofiltered (StructuredArrow t j)] :
    along X Z (f ≫ g) = along X Y f ≫ along Y Z g := by
  let k := Classical.arbitrary (StructuredArrow t j)
  apply (Z.atModel k).property.hom_ext
  · rw [along_model, Category.assoc, along_model, along_model]
    change (X.atModel (StructuredArrow.mk ((f ≫ g) ≫ k.hom))).val =
      (X.atModel (StructuredArrow.mk (f ≫ g ≫ k.hom))).val
    rw [Category.assoc]
  · rw [along_proj, Category.assoc, along_proj, ← Category.assoc, along_proj,
      r.map_comp, Category.assoc]

end Value

end Approximation

end Nyll.ModuliOfCurves.Comparison
