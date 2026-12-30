/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Tensor.Hypercover
public import Nyll.EtaleHomotopy.TopologicalType.Diagram

/-!
# The diagonal of a tensor hypercover

Taking connected components of the diagonal of the tensor gives the
cartesian product of the original simplicial set of components with the
simplicial set of labels. This isomorphism is natural in both variables.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

open MonoidalCategory

namespace HRR

variable {P : PointFamily.{u}} {X Y : P.Base} {K L : SSet.{u}}
  {U : HRR P X.obj} {V : HRR P Y.obj}

theorem tensor_diagonal_map (X : P.Base) (K : SSet.{u}) (U : HRR P X.obj)
    {s t : SimplexCategoryᵒᵖ} (a : s ⟶ t) :
    (ordinary (tensorBase X K) (U.tensor K)).diagonal.map a =
      Copies.map ((ordinary X U).diagonal.map a) (K.map a) :=
  (Copies.map_comp ((U.map a).app s.unop.len trivial) ((U.row t).map a.unop trivial trivial)
    (K.map a) id).symm

/-- The diagonal comparison at one hypercover. -/
def tensorStageIso (X : P.Base) (K : SSet.{u}) (U : HRR P X.obj) :
    (diagram X).obj U ⊗ K ≅ (diagram (tensorBase X K)).obj (U.tensor K) :=
  NatIso.ofComponents
    (fun s => (Copies.componentEquiv ((ordinary X U).diagonal.obj s) (K.obj s)).toIso)
    fun {s t} a => by
      apply ConcreteCategory.hom_ext
      rintro ⟨x, b⟩
      change Copies.componentEquiv _ _
          (schemeComponents.map ((ordinary X U).diagonal.map a) x, K.map a b) =
        schemeComponents.map ((ordinary (tensorBase X K) (U.tensor K)).diagonal.map a)
          (Copies.componentEquiv _ _ (x, b))
      erw [tensor_diagonal_map X K U a]
      exact (Copies.componentEquiv_map _ _ x b).symm

/-- Naturality on maps of hypercovers over arbitrary base maps. -/
@[reassoc]
theorem tensorStageIso_naturality {f : X.obj ⟶ Y.obj} (φ : U.OverHom V f) (g : K ⟶ L) :
    (stageMap (X := X) (Y := Y) φ ⊗ₘ g) ≫ (tensorStageIso Y L V).hom =
      (tensorStageIso X K U).hom ≫
        stageMap (X := tensorBase X K) (Y := tensorBase Y L) (tensorOverHom φ g) := by
  apply NatTrans.ext
  funext s
  apply ConcreteCategory.hom_ext
  rintro ⟨x, b⟩
  exact (Copies.componentEquiv_map ((φ.app s).app s.unop.len trivial) (g.app s) x b).symm

/-- The natural comparison of diagrams for a fixed label set. -/
def tensorDiagramIso (X : P.Base) (K : SSet.{u}) :
    tensorIndex P X.obj K ⋙ diagram (tensorBase X K) ≅ diagram X ⋙ MonoidalCategory.tensorRight K :=
  (NatIso.ofComponents (F := diagram X ⋙ MonoidalCategory.tensorRight K)
    (G := tensorIndex P X.obj K ⋙ diagram (tensorBase X K)) (tensorStageIso X K)
    fun i => tensorStageIso_naturality (X := X) (Y := X) (overId i) (𝟙 K)).symm

end HRR

end EtaleHomotopy
