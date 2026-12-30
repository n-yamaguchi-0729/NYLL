/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Ordinary
public import Nyll.EtaleHomotopy.Hypercover.Family

/-!
# Rigid hypercovers of a simplicial scheme

Friedlander, *Étale Homotopy of Simplicial Schemes*, Proposition 4.3.
The horizontal simplicial identities and the naturality of every family of
row maps follow from rigidity over a fixed morphism of schemes.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

/-- A rigid hypercover of a simplicial scheme. The first index is the degree
of the base, the second is the hypercover degree. -/
structure SimplicialRigidHypercover (P : PointFamily.{u}) (X : SimplicialObject Scheme.{u}) where
  /-- The rigid covering of each row. -/
  row (s : SimplexCategoryᵒᵖ) : RigidHypercover P (X.obj s)
  /-- The maps along simplicial operators are rigid. -/
  map {s t : SimplexCategoryᵒᵖ} (a : s ⟶ t) : (row s).Hom (row t) (X.map a)

namespace SimplicialRigidHypercover

variable {P : PointFamily.{u}} {X Y Z : SimplicialObject Scheme.{u}}
  {U : SimplicialRigidHypercover P X} {V : SimplicialRigidHypercover P Y}
  {W : SimplicialRigidHypercover P Z} {f : X ⟶ Y} {g : Y ⟶ Z}

/-- Degeneracies in the hypercover direction preserve the markings, row by row. -/
def Pointed (U : SimplicialRigidHypercover P X) : Prop := ∀ s, (U.row s).Pointed

@[simp]
theorem map_id (U : SimplicialRigidHypercover P X) (s : SimplexCategoryᵒᵖ) (n : ℕ) :
    (U.map (𝟙 s)).app n trivial = 𝟙 _ :=
  ((U.map (𝟙 s)).changeBase (X.map_id s)).app_eq (U.row s).id n trivial

theorem map_comp (U : SimplicialRigidHypercover P X) {s t r : SimplexCategoryᵒᵖ}
    (a : s ⟶ t) (b : t ⟶ r) (n : ℕ) :
    (U.map (a ≫ b)).app n trivial =
      (U.map a).app n trivial ≫ (U.map b).app n trivial :=
  ((U.map (a ≫ b)).changeBase (X.map_comp a b)).app_eq ((U.map a).comp (U.map b)) n trivial

/-- A morphism over a simplicial base map. No separate naturality axiom is needed. -/
@[ext]
structure Hom (U : SimplicialRigidHypercover P X) (V : SimplicialRigidHypercover P Y)
    (f : X ⟶ Y) : Type (u + 1) where
  /-- The rigid maps on the rows. -/
  app (s : SimplexCategoryᵒᵖ) : (U.row s).Hom (V.row s) (f.app s)

instance : Subsingleton (U.Hom V f) where
  allEq _ _ := Hom.ext (Subsingleton.elim _ _)

@[reassoc]
theorem Hom.naturality (φ : U.Hom V f) {s t : SimplexCategoryᵒᵖ} (a : s ⟶ t) (n : ℕ) :
    (U.map a).app n trivial ≫ (φ.app t).app n trivial =
      (φ.app s).app n trivial ≫ (V.map a).app n trivial :=
  (((U.map a).comp (φ.app t)).changeBase (f.naturality a)).app_eq
    ((φ.app s).comp (V.map a)) n trivial

/-- Identity over the base. -/
def id (U : SimplicialRigidHypercover P X) : U.Hom U (𝟙 X) where
  app s := (U.row s).id

/-- Composite of rigid maps. -/
def Hom.comp (φ : U.Hom V f) (ψ : V.Hom W g) : U.Hom W (f ≫ g) where
  app s := (φ.app s).comp (ψ.app s)

/-- Transport across equality of the prescribed base map. -/
def Hom.changeBase (φ : U.Hom V f) {f' : X ⟶ Y} (e : f = f') : U.Hom V f' where
  app s := (φ.app s).changeBase (congrArg (fun a : X ⟶ Y => a.app s) e)

/-- Forget the rigid structures, for a family that sees each base scheme. -/
def toHypercover (U : SimplicialRigidHypercover P X) (h : ∀ s, P.Covers (X.obj s)) :
    SimplicialHypercover X where
  row s := (U.row s).toHypercover (h s)
  map a := (U.map a).toHom
  map_id := U.map_id
  map_comp a b := U.map_comp a b

/-- Forget the marked points on a morphism. -/
def Hom.toHypercover (φ : U.Hom V f) (h : ∀ s, P.Covers (X.obj s))
    (k : ∀ s, P.Covers (Y.obj s)) : (U.toHypercover h).Hom (V.toHypercover k) f where
  app s := (φ.app s).toHom
  naturality a n := φ.naturality a n

end SimplicialRigidHypercover

end EtaleHomotopy
