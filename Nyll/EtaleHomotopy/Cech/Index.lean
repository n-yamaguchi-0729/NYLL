/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Index
public import Nyll.EtaleHomotopy.Hypercover.Vertices

/-!
# Rigid coverings of a simplicial scheme

The Čech index category of Friedlander, Definition 4.4, consists of a rigid
covering in each base degree, with rigid maps covering the simplicial operators.
Rigidity makes every compatible family of row maps natural.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

/-- A rigid covering of a simplicial scheme. -/
structure RC (P : PointFamily.{u}) (X : SimplicialObject Scheme.{u}) where
  /-- The total simplicial scheme. -/
  total : SimplicialObject Scheme.{u}
  /-- The covering map. -/
  π : total ⟶ X
  /-- Rigid covering at every level. -/
  cover (s : SimplexCategoryᵒᵖ) : RigidCover P (π.app s)
  /-- Every structure map preserves the specified lifts. -/
  isHom : ∀ {s t : SimplexCategoryᵒᵖ} (a : s ⟶ t),
    (cover s).IsHom (cover t) (X.map a) (total.map a)

namespace RC

variable {P : PointFamily.{u}} {X Y Z : SimplicialObject Scheme.{u}}
  {U U' : RC P X} {V V' : RC P Y} {W : RC P Z} {f : X ⟶ Y} {g : Y ⟶ Z}

instance (U : RC P X) (s : SimplexCategoryᵒᵖ) : Etale (U.π.app s) := (U.cover s).etale

/-- A map of rigid coverings over a specified map of simplicial schemes. -/
@[ext]
structure OverHom (U : RC P X) (V : RC P Y) (f : X ⟶ Y) : Type (u + 1) where
  /-- The level maps. -/
  app (s : SimplexCategoryᵒᵖ) : U.total.obj s ⟶ V.total.obj s
  /-- The level maps respect the rigid structures. -/
  isHom (s : SimplexCategoryᵒᵖ) : (U.cover s).IsHom (V.cover s) (f.app s) (app s)

instance : Subsingleton (U.OverHom V f) where
  allEq φ ψ := OverHom.ext (funext fun s => (φ.isHom s).unique (ψ.isHom s))

@[reassoc]
theorem OverHom.naturality (φ : U.OverHom V f) {s t : SimplexCategoryᵒᵖ} (a : s ⟶ t) :
    U.total.map a ≫ φ.app t = φ.app s ≫ V.total.map a := by
  have e := (U.isHom a).comp (φ.isHom t)
  rw [f.naturality] at e
  exact e.unique ((φ.isHom s).comp (V.isHom a))

/-- The map between the total simplicial schemes. -/
def OverHom.totalMap (φ : U.OverHom V f) : U.total ⟶ V.total where
  app := φ.app
  naturality _ _ a := φ.naturality a

@[reassoc]
theorem OverHom.comm (φ : U.OverHom V f) : φ.totalMap ≫ V.π = U.π ≫ f := by
  ext s : 1
  exact (φ.isHom s).comm

/-- Identity rigid morphism. -/
def id (U : RC P X) : U.OverHom U (𝟙 X) where
  app _ := 𝟙 _
  isHom s := (U.cover s).isHom_id

/-- Composition over the composite base morphism. -/
def OverHom.comp (φ : U.OverHom V f) (ψ : V.OverHom W g) : U.OverHom W (f ≫ g) where
  app s := φ.app s ≫ ψ.app s
  isHom s := (φ.isHom s).comp (ψ.isHom s)

/-- Change the prescribed base map by equality. -/
def OverHom.changeBase (φ : U.OverHom V f) {f' : X ⟶ Y} (e : f = f') : U.OverHom V f' where
  app := φ.app
  isHom s := by rw [← e]; exact φ.isHom s

instance : SmallCategory (RC P X) where
  Hom U V := U.OverHom V (𝟙 X)
  id := id
  comp φ ψ := (φ.comp ψ).changeBase (Category.id_comp _)
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

instance : Quiver.IsThin (RC P X) := fun _ _ =>
  inferInstanceAs (Subsingleton (OverHom _ _ _))

/-- A refinement is a morphism over the identity. -/
abbrev overId (φ : U ⟶ U') : U.OverHom U' (𝟙 X) := φ

/-- Precompose by a refinement. -/
def precomp (i : U' ⟶ U) (φ : U.OverHom V f) : U'.OverHom V f :=
  ((overId i).comp φ).changeBase (Category.id_comp _)

/-- Postcompose by a refinement. -/
def postcomp (φ : U.OverHom V f) (i : V ⟶ V') : U.OverHom V' f :=
  (φ.comp (overId i)).changeBase (Category.comp_id _)

end RC

namespace HRR

variable {P : PointFamily.{u}} {X Y : SimplicialObject Scheme.{u}}

/-- The rigid covering of vertices in an object of the rigid hypercover category. -/
def vertices (U : HRR P X) : RC P X where
  total :=
    { obj := fun s => (U.row s).obj 0 trivial
      map := fun a => (U.map a).app 0 trivial
      map_id := fun s => U.map_id s 0
      map_comp := fun a b => U.map_comp a b 0 }
  π :=
    { app := fun s => (U.row s).π 0 trivial
      naturality := fun _ _ a => (U.map a).w 0 trivial }
  cover s := (U.row s).vertexCover trivial
  isHom a := (U.map a).vertexCover_isHom trivial

/-- A rigid morphism of hypercovers gives a morphism of vertex coverings. -/
def verticesMap {U : HRR P X} {V : HRR P Y} {f : X ⟶ Y} (φ : U.OverHom V f) :
    U.vertices.OverHom V.vertices f where
  app s := (φ.app s).app 0 trivial
  isHom s := (φ.app s).vertexCover_isHom trivial

/-- Restriction to vertices as an index functor. -/
def vertexFunctor (P : PointFamily.{u}) (X : SimplicialObject Scheme.{u}) :
    HRR P X ⥤ RC P X where
  obj := vertices
  map i := verticesMap (overId i)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

end HRR

end EtaleHomotopy
