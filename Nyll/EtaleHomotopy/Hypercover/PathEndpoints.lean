/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.PathBoundary
public import Nyll.EtaleHomotopy.Hypercover.FiberProduct

/-!
# Specialness of the endpoint map

A pair of vertices in the path target specifies both ends of the lifting
prism. The result on geometric points implies that the endpoint map is
special in Friedlander's sense.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X Y Z : Scheme.{u}}

/-- A triangle of maps on lower degrees gives a triangle of matching maps. -/
theorem EtaleDiagram.Hom.matchingMap_triangle {n : ℕ}
    {A : EtaleDiagram X (belowDegree n)} {B : EtaleDiagram Y (belowDegree n)}
    {C : EtaleDiagram Z (belowDegree n)} {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z}
    (a : A.Hom B f) (b : B.Hom C g) (c : A.Hom C k) (e : f ≫ g = k)
    (h : ∀ m hm, a.app m hm ≫ b.app m hm = c.app m hm) :
    a.matchingMap ≫ b.matchingMap = c.matchingMap := by
  have he : (a.comp b).changeBase e = c := EtaleDiagram.Hom.ext (funext fun m => funext (h m))
  rw [← matchingMap_comp, ← matchingMap_changeBase _ e, he]

namespace Hypercover

variable {T : EtaleDiagram X allDegrees} {f : X ⟶ Y} (U V : Hypercover Y)

/-- First projection from a product of ordinary hypercovers. -/
def fst : (U.product V).Hom U (𝟙 Y) := EtaleDiagram.fiberFst U.toBase V.toBase

/-- Second projection from a product of ordinary hypercovers. -/
def snd : (U.product V).Hom V (𝟙 Y) := EtaleDiagram.fiberSnd U.toBase V.toBase

/-- A pair of maps over the same base map determines a map into the product. -/
def pair (a : T.Hom U.toEtaleDiagram f) (b : T.Hom V.toEtaleDiagram f) :
    T.Hom (U.product V).toEtaleDiagram f :=
  EtaleDiagram.fiberLift U.toBase V.toBase a b (fun n hn => (a.w n hn).trans (b.w n hn).symm)

@[reassoc (attr := simp)]
theorem pair_fst (a : T.Hom U.toEtaleDiagram f) (b : T.Hom V.toEtaleDiagram f) (n : ℕ) :
    (pair U V a b).app n trivial ≫ (fst U V).app n trivial = a.app n trivial :=
  EtaleDiagram.fiberLift_fst _ _ _ _ _ _ _

@[reassoc (attr := simp)]
theorem pair_snd (a : T.Hom U.toEtaleDiagram f) (b : T.Hom V.toEtaleDiagram f) (n : ℕ) :
    (pair U V a b).app n trivial ≫ (snd U V).app n trivial = b.app n trivial :=
  EtaleDiagram.fiberLift_snd _ _ _ _ _ _ _

/-- Equality in a product of hypercovers is detected by the two projections. -/
theorem product_ext {S : Scheme.{u}} {n : ℕ} {a b : S ⟶ (U.product V).obj n trivial}
    (h : a ≫ (fst U V).app n trivial = b ≫ (fst U V).app n trivial)
    (h' : a ≫ (snd U V).app n trivial = b ≫ (snd U V).app n trivial) :
    a = b := EtaleDiagram.fiber_ext U.toBase V.toBase h h'

/-- The map recording the two endpoints of every path. -/
def pathEndpoints : U.path.Hom (U.product U).toEtaleDiagram (𝟙 Y) :=
  pair U U (U.endpoint 0) (U.endpoint 1)

/-- The projection to the chosen endpoint from a pair of simplices. -/
def endpointProjection (e : Fin 2) : (U.product U).Hom U (𝟙 Y) :=
  if e = 0 then fst U U else snd U U

@[reassoc]
theorem pathEndpoints_proj (e : Fin 2) (n : ℕ) :
    U.pathEndpoints.app n trivial ≫ (U.endpointProjection e).app n trivial =
      (U.endpoint e).app n trivial := by
  fin_cases e
  · exact pair_fst U U (U.endpoint 0) (U.endpoint 1) n
  · exact pair_snd U U (U.endpoint 0) (U.endpoint 1) n

/-- The map of paths to pairs of endpoints is special. -/
theorem isSpecial_pathEndpoints : U.pathEndpoints.IsSpecial := by
  apply EtaleDiagram.Hom.isSpecial_of_lift
  intro P i n hn b y h
  let z (e : Fin 2) := y ≫ (U.endpointProjection e).app n trivial
  have hz (e : Fin 2) :
      b ≫ ((U.endpoint e).prior n trivial).matchingMap = z e ≫ U.comparison n trivial := by
    have eq := EtaleDiagram.Hom.matchingMap_triangle
      (U.pathEndpoints.prior n trivial) ((U.endpointProjection e).prior n trivial)
      ((U.endpoint e).prior n trivial) (Category.id_comp _) (fun m _ => U.pathEndpoints_proj e m)
    rw [← eq, ← Category.assoc, h, Category.assoc,
      ← (U.endpointProjection e).comparison_naturality, ← Category.assoc]
  obtain ⟨t, ht, he⟩ := U.exists_path_filler b z hz
  refine ⟨t, ht, U.product_ext U ?_ ?_⟩
  · rw [Category.assoc, pathEndpoints, pair_fst]
    exact he 0
  · rw [Category.assoc, pathEndpoints, pair_snd]
    exact he 1

/-- The diagram of paths is itself a hypercover. -/
def pathObject : Hypercover Y :=
  ofSpecial (V := U.product U) U.isSpecial_pathEndpoints

end Hypercover

end EtaleHomotopy
