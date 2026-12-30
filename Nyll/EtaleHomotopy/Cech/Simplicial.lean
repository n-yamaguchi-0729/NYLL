/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Cech.Maps
public import Nyll.EtaleHomotopy.Hypercover.Edges

/-!
# Čech hypercovers of simplicial schemes

The row of vertices of a hypercover forms a covering of the simplicial base.
Conversely an étale covering of simplicial schemes gives a hypercover by
taking the Čech nerve at every level, as in Friedlander, §3.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace SimplicialHypercover

variable {X Y A B : SimplicialObject Scheme.{u}}

/-- The simplicial scheme of vertices of the rows. -/
def vertices (U : SimplicialHypercover X) : SimplicialObject Scheme.{u} where
  obj s := (U.row s).obj 0 trivial
  map a := (U.map a).app 0 trivial
  map_id s := U.map_id s 0
  map_comp a b := U.map_comp a b 0

/-- The covering obtained in hypercover degree zero. -/
def vertexMap (U : SimplicialHypercover X) : U.vertices ⟶ X where
  app s := (U.row s).π 0 trivial
  naturality _ _ a := (U.map a).w 0 trivial

instance (U : SimplicialHypercover X) (s : SimplexCategoryᵒᵖ) :
    Etale (U.vertexMap.app s) := (U.row s).etale 0 trivial

instance (U : SimplicialHypercover X) (s : SimplexCategoryᵒᵖ) :
    Surjective (U.vertexMap.app s) := (U.row s).surjective_π 0

variable {U : SimplicialHypercover X} {V : SimplicialHypercover Y} {f : X ⟶ Y}

/-- The induced map of simplicial schemes of vertices. -/
def Hom.vertices (φ : U.Hom V f) : U.vertices ⟶ V.vertices where
  app s := (φ.app s).app 0 trivial
  naturality _ _ a := φ.naturality a 0

@[reassoc]
theorem Hom.vertices_vertexMap (φ : U.Hom V f) :
    φ.vertices ≫ V.vertexMap = U.vertexMap ≫ f := by
  ext s : 1
  exact (φ.app s).w 0 trivial

open EtaleDiagram.Cech

variable (p : B ⟶ Y) [∀ s, Etale (p.app s)] [∀ s, Surjective (p.app s)]

/-- The Čech nerve of a levelwise étale covering of simplicial schemes. -/
def cech : SimplicialHypercover Y where
  row s := Hypercover.cech (p.app s)
  map {s t} a := EtaleDiagram.Cech.map (p.app t) (p.app s) (B.map a) (Y.map a)
    (p.naturality a)
  map_id s n := EtaleDiagram.Cech.map_id (p.app s) _ _ (p.naturality (𝟙 s)) (B.map_id s) n
  map_comp {s t r} a b n :=
    EtaleDiagram.Cech.map_comp (p.app r) (p.app t) (p.app s) _ _ (p.naturality b) _ _
      (p.naturality a) _ _ (p.naturality (a ≫ b)) (B.map_comp a b) n

/-- The vertex projections in the rows of the simplicial Čech nerve. -/
def cechProj (s : SimplexCategoryᵒᵖ) {n : ℕ} (i : Fin (n + 1)) :
    ((cech p).row s).obj n trivial ⟶ B.obj s := proj (p.app s) i

@[reassoc (attr := simp)]
theorem cech_map_proj {s t : SimplexCategoryᵒᵖ} (a : s ⟶ t) (n : ℕ) (i : Fin (n + 1)) :
    ((cech p).map a).app n trivial ≫ cechProj p t i = cechProj p s i ≫ B.map a :=
  map_app_proj (p.app t) (p.app s) (B.map a) (Y.map a) (p.naturality a) _ _

/-- A simplicial map on the vertices over a map of bases induces a map of hypercovers. -/
def toCech (v : U.vertices ⟶ B) (h : v ≫ p = U.vertexMap ≫ f) :
    U.Hom (cech p) f where
  app s := ofVertices (p.app s) (v.app s) (NatTrans.congr_app h s)
  naturality {s t} a n := ofVertices_naturality (p.app t) (p.app s) _ _ (p.naturality a)
    (U.map a) (v.app s) (NatTrans.congr_app h s) (v.app t) (NatTrans.congr_app h t)
    (v.naturality a) n

@[reassoc (attr := simp)]
theorem toCech_proj (v : U.vertices ⟶ B) (h : v ≫ p = U.vertexMap ≫ f)
    (s : SimplexCategoryᵒᵖ) (n : ℕ) (i : Fin (n + 1)) :
    ((toCech p v h).app s).app n trivial ≫ cechProj p s i =
      (U.row s).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) trivial trivial ≫ v.app s :=
  ofVertices_proj (p.app s) (v.app s) (NatTrans.congr_app h s) _ _

/-- The tautological projection from the zero-simplices of the Čech nerve. -/
def cechVertex : (cech p).vertices ⟶ B where
  app s := cechProj p s (n := 0) 0
  naturality _ _ a := cech_map_proj p a 0 0

@[reassoc (attr := simp)]
theorem cechVertex_p : cechVertex p ≫ p = (cech p).vertexMap := by
  ext s : 1
  exact proj_p (p.app s) (n := 0) 0

/-- The map of simplicial Čech hypercovers induced by a commutative square. -/
def cechMap (q : A ⟶ X) [∀ s, Etale (q.app s)] [∀ s, Surjective (q.app s)]
    (g : A ⟶ B) (f : X ⟶ Y) (w : g ≫ p = q ≫ f) : (cech q).Hom (cech p) f :=
  toCech p (cechVertex q ≫ g) (by rw [Category.assoc, w, cechVertex_p_assoc])

@[reassoc (attr := simp)]
theorem cechMap_proj (q : A ⟶ X) [∀ s, Etale (q.app s)] [∀ s, Surjective (q.app s)]
    (g : A ⟶ B) (f : X ⟶ Y) (w : g ≫ p = q ≫ f)
    (s : SimplexCategoryᵒᵖ) (n : ℕ) (i : Fin (n + 1)) :
    ((cechMap p q g f w).app s).app n trivial ≫ cechProj p s i =
      cechProj q s i ≫ g.app s :=
  map_app_proj (p.app s) (q.app s) (g.app s) (f.app s) (NatTrans.congr_app w s) _ _

end SimplicialHypercover

end EtaleHomotopy
