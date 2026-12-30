/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.PathMap

/-!
# The two endpoints of a simplicial path

The discrete simplicial set on two points embeds in the interval.
Its internal mapping object is the binary product, and restriction
to this discrete subset is the pair of endpoint evaluations.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed SemiCartesianMonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy.SimplicialPath

variable {X Y : SSet.{u}}

/-- The discrete pair of vertices. -/
def vertices : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} (Fin 2))

/-- Include the pair of vertices in the standard interval. -/
def vertexInclusion : vertices.{u} ⟶ Δ[1] where
  app _ := TypeCat.ofHom fun v => SSet.stdSimplex.objMk (OrderHom.const _ v.down)
  naturality _ _ _ := rfl

instance : Mono vertexInclusion.{u} := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro a b h
  exact ULift.ext (congrArg (fun z => SSet.stdSimplex.asOrderHom z 0) h)

/-- Insert the chosen vertex alongside a simplex. -/
def insertVertex (i : Fin 2) (X : SSet.{u}) : X ⟶ vertices ⊗ X where
  app _ := TypeCat.ofHom fun z => (ULift.up i, z)
  naturality _ _ _ := rfl

/-- Maps out of the discrete pair are determined by both restrictions. -/
theorem vertices_ext {a b : vertices ⊗ X ⟶ Y}
    (h₀ : insertVertex 0 X ≫ a = insertVertex 0 X ≫ b)
    (h₁ : insertVertex 1 X ≫ a = insertVertex 1 X ≫ b) : a = b := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_
  obtain ⟨⟨i⟩, x⟩ := z
  fin_cases i
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ n) x
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) x

/-- Select the first or second coordinate according to a discrete vertex. -/
def selectCoordinate (Y : SSet.{u}) : vertices ⊗ (Y ⊗ Y) ⟶ Y where
  app _ := TypeCat.ofHom fun z => if z.1.down = 0 then z.2.1 else z.2.2
  naturality {_ _} f := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    obtain ⟨⟨i⟩, x⟩ := z
    fin_cases i <;> rfl

/-- Decode an internal map from two vertices by evaluation at one of the vertices. -/
def coordinate (i : Fin 2) (Y : SSet.{u}) : (ihom vertices).obj Y ⟶ Y :=
  insertVertex i _ ≫ uncurry (𝟙 _)

/-- Evaluation of the adjoint of a map at a vertex. -/
theorem comp_coordinate (i : Fin 2) (f : X ⟶ (ihom vertices).obj Y) :
    f ≫ coordinate i Y = insertVertex i X ≫ uncurry f := by
  have e : f ≫ insertVertex i _ = insertVertex i X ≫ vertices ◁ f := rfl
  rw [coordinate, ← Category.assoc, e, Category.assoc, ← uncurry_natural_left, Category.comp_id]

/-- Pairing the two evaluations identifies the internal map object with a product. -/
def verticesIso (Y : SSet.{u}) : (ihom vertices).obj Y ≅ Y ⊗ Y where
  hom := CartesianMonoidalCategory.lift (coordinate 0 Y) (coordinate 1 Y)
  inv := curry (selectCoordinate Y)
  hom_inv_id := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    apply vertices_ext <;> rfl
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, comp_coordinate, uncurry_curry]
      rfl
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, comp_coordinate, uncurry_curry]
      rfl

/-- Simultaneous evaluation at the two ends of the interval. -/
def endpoints (Y : SSet.{u}) : paths Y ⟶ Y ⊗ Y :=
  CartesianMonoidalCategory.lift (start Y) (finish Y)

@[reassoc]
theorem endpoints_fst (Y : SSet.{u}) : endpoints Y ≫ fst _ _ = start Y :=
  CartesianMonoidalCategory.lift_fst _ _

@[reassoc]
theorem endpoints_snd (Y : SSet.{u}) : endpoints Y ≫ snd _ _ = finish Y :=
  CartesianMonoidalCategory.lift_snd _ _

/-- The endpoint pair is precomposition with the inclusion of the two vertices. -/
theorem endpoints_eq (Y : SSet.{u}) :
    endpoints Y = (pre vertexInclusion).app Y ≫ (verticesIso Y).hom := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [endpoints_fst, Category.assoc]
    change start Y = _ ≫ CartesianMonoidalCategory.lift _ _ ≫ fst _ _
    rw [CartesianMonoidalCategory.lift_fst, comp_coordinate, uncurry_pre]
    rfl
  · rw [endpoints_snd, Category.assoc]
    change finish Y = _ ≫ CartesianMonoidalCategory.lift _ _ ≫ snd _ _
    rw [CartesianMonoidalCategory.lift_snd, comp_coordinate, uncurry_pre]
    rfl

end EtaleHomotopy.SimplicialPath
