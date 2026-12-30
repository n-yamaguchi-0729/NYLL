/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Tensor.Components
public import Nyll.EtaleHomotopy.TopologicalType.Base
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Tensoring simplicial schemes with simplicial sets

The tensor has one copy of the base in degree s for each s-simplex of
the simplicial set. Both variables are functorial.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {P : PointFamily.{u}} {X Y Z : SimplicialObject Scheme.{u}} {K L M : SSet.{u}}

/-- The tensor of a simplicial scheme and a simplicial set. -/
def tensorScheme (X : SimplicialObject Scheme.{u}) (K : SSet.{u}) :
    SimplicialObject Scheme.{u} where
  obj s := Copies (X.obj s) (K.obj s)
  map a := Copies.map (X.map a) (K.map a)
  map_id s := by
    rw [X.map_id, K.map_id]
    exact Copies.map_id _ _
  map_comp a b := by
    rw [X.map_comp, K.map_comp]
    exact Copies.map_comp _ _ (K.map a) (K.map b)

/-- The induced map of tensors. -/
def tensorSchemeMap (f : X ⟶ Y) (g : K ⟶ L) : tensorScheme X K ⟶ tensorScheme Y L where
  app s := Copies.map (f.app s) (g.app s)
  naturality s t a := by
    dsimp only [tensorScheme]
    rw [← Copies.map_comp, ← Copies.map_comp, f.naturality]
    exact congrArg (Copies.map _) (funext fun b => ConcreteCategory.congr_hom (g.naturality a) b)

@[simp]
theorem tensorSchemeMap_id (X : SimplicialObject Scheme.{u}) (K : SSet.{u}) :
    tensorSchemeMap (𝟙 X) (𝟙 K) = 𝟙 (tensorScheme X K) :=
  NatTrans.ext (funext fun _ => Copies.map_id _ _)

theorem tensorSchemeMap_comp (f : X ⟶ Y) (f' : Y ⟶ Z) (g : K ⟶ L) (g' : L ⟶ M) :
    tensorSchemeMap (f ≫ f') (g ≫ g') = tensorSchemeMap f g ≫ tensorSchemeMap f' g' :=
  NatTrans.ext (funext fun s =>
    Copies.map_comp (f.app s) (f'.app s) (g.app s) (g'.app s))

/-- The first projection of the tensor. -/
def tensorSchemeProjection (X : SimplicialObject Scheme.{u}) (K : SSet.{u}) :
    tensorScheme X K ⟶ X where
  app s := Copies.fold (X.obj s) (K.obj s)
  naturality _ _ a := Copies.map_fold (X.map a) (K.map a)

@[reassoc]
theorem tensorSchemeMap_projection (f : X ⟶ Y) (g : K ⟶ L) :
    tensorSchemeMap f g ≫ tensorSchemeProjection Y L = tensorSchemeProjection X K ≫ f :=
  NatTrans.ext (funext fun s => Copies.map_fold (f.app s) (g.app s))

instance [LocallyNoetherianLevels X] (K : SSet.{u}) :
    LocallyNoetherianLevels (tensorScheme X K) where
  level s := by
    have := LocallyNoetherianLevels.level (X := X) s
    exact inferInstanceAs (IsLocallyNoetherian (Copies (X.obj s) (K.obj s)))

/-- Tensoring preserves the category of admissible bases. -/
def tensorBase (X : P.Base) (K : SSet.{u}) : P.Base :=
  P.base (tensorScheme X.obj K) fun s => Copies.covers (PointFamily.covers_levels X s) _

/-- Tensor a map of admissible bases with a map of simplicial sets. -/
def tensorBaseMap {X Y : P.Base} (f : X ⟶ Y) (g : K ⟶ L) :
    tensorBase X K ⟶ tensorBase Y L :=
  ObjectProperty.homMk (tensorSchemeMap f.hom g)

/-- The endofunctor defined by tensoring with a fixed simplicial set. -/
def tensorFunctor (P : PointFamily.{u}) (K : SSet.{u}) : P.Base ⥤ P.Base where
  obj X := tensorBase X K
  map f := tensorBaseMap f (𝟙 K)
  map_id X := ObjectProperty.hom_ext _ (tensorSchemeMap_id X.obj K)
  map_comp {X Y Z} f g := by
    apply ObjectProperty.hom_ext
    change tensorSchemeMap (f.hom ≫ g.hom) (𝟙 K) = _
    exact (congrArg (tensorSchemeMap (f.hom ≫ g.hom)) (Category.id_comp (𝟙 K)).symm).trans
      (tensorSchemeMap_comp _ _ _ _)

end EtaleHomotopy
