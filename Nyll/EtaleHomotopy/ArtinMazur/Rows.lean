/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.ArtinMazur.Functor
public import Nyll.EtaleHomotopy.Hypercover.RowRestriction
public import Nyll.EtaleHomotopy.Pro.Levelwise

/-!
# The simplicial diagram of row homotopy types

The restriction functors at different degrees have different target
categories. After passing to homotopy types they form one simplicial
diagram on any fixed index of hypercovers. This permits comparisons
that do not require initiality on the full simplicial index.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace SimplicialHR

variable {X : SimplicialObject Scheme.{u}} {s t r : SimplexCategoryᵒᵖ}

/-- The diagram on a given row, retaining the full index. -/
def row (X : SimplicialObject Scheme.{u}) (s : SimplexCategoryᵒᵖ) :
    SimplicialHR X ⥤ HoSSet.{u} := evaluate X s ⋙ HR.diagram (X.obj s)

private theorem naturality {U V : SimplicialHypercover X}
    (φ : U.Hom V (𝟙 X)) (a : s ⟶ t) :
    (φ.app s).hoMap ≫ (V.map a).hoMap = (U.map a).hoMap ≫ (φ.app t).hoMap := by
  rw [← EtaleDiagram.Hom.hoMap_comp, ← EtaleDiagram.Hom.hoMap_comp]
  apply congrArg (components ⋙ simplicialHomotopyType).map
  apply NatTrans.ext
  exact funext fun n => (φ.naturality a n.unop.len).symm

/-- The transition between two row diagrams. -/
def rowMap (a : s ⟶ t) : row X s ⟶ row X t where
  app U := (U.as.map a).hoMap
  naturality U V i := by
    obtain ⟨φ, rfl⟩ := map_surjective U.as V.as i
    exact naturality φ a

/-- The rows of the diagram on all hypercovers, with their horizontal operators. -/
def rows (X : SimplicialObject Scheme.{u}) :
    SimplexCategoryᵒᵖ ⥤ SimplicialHR X ⥤ HoSSet.{u} where
  obj := row X
  map a := rowMap a
  map_id s := by
    apply NatTrans.ext
    funext U
    have e : (U.as.map (𝟙 s)).simplicial =
        𝟙 (U.as.row s).simplicial := NatTrans.ext (funext fun n => U.as.map_id s n.unop.len)
    exact (congrArg (components ⋙ simplicialHomotopyType).map e).trans
      ((components ⋙ simplicialHomotopyType).map_id _)
  map_comp {s t r} a b := by
    apply NatTrans.ext
    funext U
    have e : (U.as.map (a ≫ b)).simplicial =
        (U.as.map a).simplicial ≫ (U.as.map b).simplicial :=
      NatTrans.ext (funext fun n => U.as.map_comp a b n.unop.len)
    exact (congrArg (components ⋙ simplicialHomotopyType).map e).trans
      ((components ⋙ simplicialHomotopyType).map_comp _ _)

variable {I : Type (u + 1)} [SmallCategory I] [IsCofiltered I] (i : I ⥤ SimplicialHR X)

/-- Row homotopy types indexed by a specified cofiltered system of hypercovers. -/
def proRows : SimplexCategoryᵒᵖ ⥤ ProHoSSet.{u} :=
  rows X ⋙ (Functor.whiskeringLeft I (SimplicialHR X) HoSSet.{u}).obj i ⋙
    Pro.ofFunctor I HoSSet.{u}

/-- The isomorphism with the ordinary Artin–Mazur types under the rowwise
initiality condition. -/
def proRowsIso (h : ∀ s, (i ⋙ evaluate X s).Initial) :
    X ⋙ artinMazur ≅ proRows i :=
  NatIso.ofComponents
    (fun s => @Pro.reindexIso _ _ (artinMazurType (X.obj s)) _ _ _ (i ⋙ evaluate X s) (h s))
    fun {s t} a => by
      apply Pro.Hom.ext
      intro j
      let U := (i.obj j).as
      refine ((artinMazurType (X.obj t)).comp_reindexHom_app (i ⋙ evaluate X t)
        (artinMazurTypeMap (X.map a)) j).trans ?_
      refine (artinMazurTypeMap_app (U.map a)).trans ?_
      exact congrArg ((artinMazurType (X.obj s)).stage (HR.obj (U.row s)))
        (Category.id_comp (U.map a).hoMap).symm

end SimplicialHR

end EtaleHomotopy
