/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.PointedTypeMap

/-!
# Functoriality and reindexing of pointed pro-homotopy types

The representative formula proves both composition and compatibility
with passage to a full subdiagram containing the necessary pullbacks.
Specializing to the identity indexing diagrams gives functoriality of
the pointed hypercover type.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PointedHR

open PointedHypercover

variable {X Y Z : SimplicialObject Scheme.{u}} {T : Scheme.{u}}
  {x : T ⟶ X _⦋0⦌} {y : T ⟶ Y _⦋0⦌} {z : T ⟶ Z _⦋0⦌}
  {f : X ⟶ Y} {g : Y ⟶ Z} {h : x ≫ f.app (op ⦋0⦌) = y}
  {k : y ≫ g.app (op ⦋0⦌) = z} {m : x ≫ (f ≫ g).app (op ⦋0⦌) = z}
  {I J K : Type (u + 1)} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  [IsCofiltered I] [IsCofiltered J] [IsCofiltered K] (t : T)
  {D : I ⥤ PointedHR x} {E : J ⥤ PointedHR y} {F : K ⥤ PointedHR z} [D.Full]

theorem mapAlong_id (l : ∀ j, ContainsPullback D (𝟙 X) (Category.comp_id _) (D.obj j).as) :
    mapAlong t l = 𝟙 (typeAlong t D) := by
  apply Pro.Hom.ext
  intro j
  refine (mapAlong_app t l (i := j) (j := j) (MapOver.ofHom (𝟙 _))).trans ?_
  exact congrArg ((typeAlong t D).stage j) ((stages x t ⋙ pointedHomotopyType).map_id _)

theorem mapAlong_comp [E.Full] (a : ∀ j, ContainsPullback D f h (E.obj j).as)
    (b : ∀ r, ContainsPullback E g k (F.obj r).as)
    (c : ∀ r, ContainsPullback D (f ≫ g) m (F.obj r).as) :
    mapAlong t a ≫ mapAlong t b = mapAlong t c := by
  apply Pro.Hom.ext
  intro r
  obtain ⟨j, ⟨q⟩⟩ := (b r).exists_map
  obtain ⟨i, ⟨p⟩⟩ := (a j).exists_map
  refine (congrArg (mapAlong t a).pull (mapAlong_app t b q)).trans ?_
  refine (congrArg ((typeAlong t D).post (pointedHomotopyType.map (q.stage t)))
    (mapAlong_app t a p)).trans ?_
  refine Eq.trans ?_ (mapAlong_app t c (p.comp q)).symm
  exact congrArg ((typeAlong t D).stage i)
    ((pointedHomotopyType.map_comp _ _).symm.trans
      (congrArg pointedHomotopyType.map (p.stage_comp q t).symm))

/-- The stagewise base maps commute with changing both index categories. -/
theorem mapAlong_reindex {I' J' : Type (u + 1)} [SmallCategory I'] [SmallCategory J']
    [IsCofiltered I'] [IsCofiltered J'] (a : I' ⥤ I) (b : J' ⥤ J) [a.Full]
    (l : ∀ j, ContainsPullback D f h (E.obj j).as)
    (l' : ∀ j, ContainsPullback (a ⋙ D) f h ((b ⋙ E).obj j).as) :
    (typeAlong t D).reindexHom a ≫ mapAlong t l' =
      mapAlong t l ≫ (typeAlong t E).reindexHom b := by
  apply Pro.Hom.ext
  intro j
  obtain ⟨i, ⟨p⟩⟩ := (l' j).exists_map
  refine (congrArg ((typeAlong t D).reindexHom a).pull (mapAlong_app t l' p)).trans ?_
  refine Eq.trans ?_ ((typeAlong t E).comp_reindexHom_app b (mapAlong t l) j).symm
  refine Eq.trans ?_ (mapAlong_app t l (i := a.obj i) (j := b.obj j) p).symm
  exact congrArg ((typeAlong t D).stage (a.obj i))
    (Category.id_comp (pointedHomotopyType.map (p.stage t)))

/-- The identity indexing diagram contains every pulled-back stage. -/
theorem containsPullback (f : X ⟶ Y) (h : x ≫ f.app (op ⦋0⦌) = y) (V : PointedHR y) :
    ContainsPullback (𝟭 (PointedHR x)) f h ((𝟭 (PointedHR y)).obj V).as :=
  ⟨(quotient x).obj (pullbackAlong f h V.as), rfl⟩

/-- The map of pointed pro-homotopy types over a pointed base map. -/
def proTypeMap (f : X ⟶ Y) (h : x ≫ f.app (op ⦋0⦌) = y) :
    proType x t ⟶ proType y t :=
  mapAlong t (D := 𝟭 (PointedHR x)) (E := 𝟭 (PointedHR y))
    (f := f) (h := h) (containsPullback f h)

theorem proTypeMap_app (h : x ≫ f.app (op ⦋0⦌) = y) {U : PointedHR x} {V : PointedHR y}
    (p : MapOver f U.as V.as) :
    (proTypeMap t f h).app V = (proType x t).stage U (pointedHomotopyType.map (p.stage t)) :=
  mapAlong_app t (D := 𝟭 (PointedHR x)) (E := 𝟭 (PointedHR y))
    (f := f) (h := h) (containsPullback f h) (i := U) (j := V) p

theorem proTypeMap_id (x : T ⟶ X _⦋0⦌) :
    proTypeMap t (𝟙 X) (x := x) (Category.comp_id _) = 𝟙 (proType x t) :=
  mapAlong_id t (D := 𝟭 (PointedHR x))
    (containsPullback (𝟙 X) (x := x) (Category.comp_id _))

theorem proTypeMap_comp (h : x ≫ f.app (op ⦋0⦌) = y) (k : y ≫ g.app (op ⦋0⦌) = z)
    (m : x ≫ (f ≫ g).app (op ⦋0⦌) = z) :
    proTypeMap t f h ≫ proTypeMap t g k = proTypeMap t (f ≫ g) m :=
  mapAlong_comp t (D := 𝟭 (PointedHR x)) (E := 𝟭 (PointedHR y)) (F := 𝟭 (PointedHR z))
    (f := f) (g := g) (h := h) (k := k) (m := m) (containsPullback f h) (containsPullback g k)
    (containsPullback (f ≫ g) m)

end EtaleHomotopy.PointedHR
