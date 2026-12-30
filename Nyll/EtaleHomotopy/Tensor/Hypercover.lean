/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Tensor.Scheme
public import Nyll.EtaleHomotopy.Tensor.Descent
public import Nyll.EtaleHomotopy.Hypercover.Refinement

/-!
# Tensoring rigid hypercovers horizontally

Choose one copy of the vertical hypercover for every simplex of the
second factor. Rigidity ensures the horizontal identities, including
naturality of all induced maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace HRR

variable {P : PointFamily.{u}} {X Y : SimplicialObject Scheme.{u}}
  {K L : SSet.{u}} {U : HRR P X} {V : HRR P Y}

/-- The rigid hypercover with one copy of the row of the given hypercover
for every simplex of the second factor. -/
def tensor (U : HRR P X) (K : SSet.{u}) : HRR P (tensorScheme X K) where
  row s := (U.row s).copies (K.obj s)
  map a := (U.map a).copies (K.map a)
  pointed s := RigidDiagram.Pointed.copies (U.pointed s) _

/-- The map on tensor hypercovers induced by maps of both factors. -/
def tensorOverHom {f : X ⟶ Y} (φ : U.OverHom V f) (g : K ⟶ L) :
    (U.tensor K).OverHom (V.tensor L) (tensorSchemeMap f g) :=
  ⟨fun s => (φ.app s).copies (g.app s)⟩

/-- Tensoring rigid hypercovers with a fixed simplicial set as a functor. -/
def tensorIndex (P : PointFamily.{u}) (X : SimplicialObject Scheme.{u}) (K : SSet.{u}) :
    HRR P X ⥤ HRR P (tensorScheme X K) where
  obj U := U.tensor K
  map i := (tensorOverHom (overId i) (𝟙 K)).changeBase (tensorSchemeMap_id X K)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The inclusion of a single copy in a given row. -/
def tensorInclusion (U : HRR P X) {s : SimplexCategoryᵒᵖ} (b : K.obj s) :
    (U.row s).Hom ((U.tensor K).row s) (Copies.ι (X.obj s) b) :=
  (U.row s).inclusion b

/-- Maps to a rigid hypercover of the tensor, described by their restrictions
at each simplex of each row. -/
def tensorHomEquiv (U : HRR P X) (W : HRR P (tensorScheme X K)) :
    (U.tensor K ⟶ W) ≃
      ∀ (s : SimplexCategoryᵒᵖ) (b : K.obj s), (U.row s).Hom (W.row s) (Copies.ι (X.obj s) b) where
  toFun i s b := ((U.tensorInclusion (K := K) b).comp ((overId i).app s)).changeBase
    (Category.comp_id _)
  invFun φ := ⟨fun s => RigidDiagram.descCopies (U := U.row s) (V := W.row s)
    (f := 𝟙 (Copies (X.obj s) (K.obj s))) (fun b => (φ s b).changeBase (Category.comp_id _).symm)⟩
  left_inv _ := Subsingleton.elim _ _
  right_inv φ := by
    funext s b
    apply RigidDiagram.Hom.ext
    exact funext fun n => funext fun hn => RigidDiagram.Hom.app_eq _ _ n hn

end HRR

end EtaleHomotopy
