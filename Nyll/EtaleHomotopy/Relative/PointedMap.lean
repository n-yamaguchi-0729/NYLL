/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.Representatives

/-!
# The pointed map of étale homotopy types

The homotopy type computed using special maps is functorial for
morphisms of pointed schemes. At a target stage its map is represented
by any marked lift to that stage. In particular the representative need
not itself be special.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {T X Y Z : Scheme.{u}} {x : T ⟶ X} {y : T ⟶ Y} {z : T ⟶ Z}
  {U : SpecialHypercover x} {V : SpecialHypercover y} {W : SpecialHypercover z}
  {f : X ⟶ Y} {g : Y ⟶ Z} (t : T)

namespace SpecialHypercover.MapOver

/-- Postcomposition of a stage representative is represented by the composite. -/
theorem post_asStage (a : U.MapOver V f) (b : V.MapOver W g) :
    (SpecialHR.proType x t).post (pointedHomotopyType.map (b.pointed t)) (a.asStage t) =
      (a.comp b).asStage t := by
  have e : pointedHomotopyType.map ((a.comp b).pointed t) =
      pointedHomotopyType.map (a.pointed t) ≫ pointedHomotopyType.map (b.pointed t) :=
    (congrArg pointedHomotopyType.map (a.pointed_comp t b)).trans
      (pointedHomotopyType.map_comp _ _)
  exact congrArg ((SpecialHR.proType x t).stage ((SpecialHR.quotient x).obj U)) e.symm

end SpecialHypercover.MapOver

namespace SpecialHR

open SpecialHypercover

/-- The map induced by a scheme morphism that preserves the given points. -/
def proMapOver (h : x ≫ f = y) : proType x t ⟶ proType y t where
  app V := (MapOver.projection h V.as).asStage t
  naturality := by
    rintro ⟨V⟩ ⟨W⟩ a
    obtain ⟨b, rfl⟩ := exists_map a
    let p := MapOver.projection h V
    let q := p.comp (MapOver.ofHom b)
    exact (MapOver.post_asStage t p (MapOver.ofHom b)).trans
      ((q.changeBase (Category.comp_id _)).asStage_eq t (MapOver.projection h W))

/-- Computation at any representative above the pointed morphism. -/
theorem proMapOver_app (h : x ≫ f = y) (a : U.MapOver V f) :
    (proMapOver t h).app ((quotient y).obj V) = a.asStage t :=
  (MapOver.projection h V).asStage_eq t a

/-- The identity scheme morphism induces the identity. -/
theorem proMapOver_id (x : T ⟶ X) :
    proMapOver t (Category.comp_id x) = 𝟙 (proType x t) := by
  apply Pro.Hom.ext
  rintro ⟨U⟩
  refine (proMapOver_app t (Category.comp_id x) (MapOver.ofHom (𝟙 U))).trans ?_
  exact congrArg ((proType x t).stage ((quotient x).obj U))
    ((SpecialHypercover.stages t x ⋙ pointedHomotopyType).map_id U)

/-- Compatibility of the induced maps with composition. -/
theorem proMapOver_comp (h : x ≫ f = y) (k : y ≫ g = z) :
    proMapOver t ((Category.assoc x f g).symm.trans ((congrArg (· ≫ g) h).trans k)) =
      proMapOver t h ≫ proMapOver t k := by
  apply Pro.Hom.ext
  rintro ⟨W⟩
  let a := MapOver.projection h (MapOver.pull k W)
  let b := MapOver.projection k W
  exact (proMapOver_app t _ (a.comp b)).trans (MapOver.post_asStage t a b).symm

/-- The pointed type as a functor on schemes under the test scheme. -/
def typeFunctor (T : Scheme.{u}) (t : T) :
    Under T ⥤ Pro.{u + 1, u + 1} HoPointedSSet.{u} where
  obj X := proType X.hom t
  map a := proMapOver t (Under.w a)
  map_id X := proMapOver_id t X.hom
  map_comp a b := proMapOver_comp t (Under.w a) (Under.w b)

end SpecialHR

end EtaleHomotopy
