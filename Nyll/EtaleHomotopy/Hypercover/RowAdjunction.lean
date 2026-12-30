/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Coextension
public import Nyll.EtaleHomotopy.Hypercover.HomotopyCategory

/-!
# Evaluation and coextension of hypercovers

The coextension from a selected row is right adjoint to evaluation on
the categories before passage to homotopy classes.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace SimplicialHypercover

variable (X : SimplicialObject Scheme.{u}) (s : SimplexCategoryᵒᵖ)

/-- Evaluation in one base degree, on actual maps of hypercovers. -/
def evaluate : SimplicialHypercover X ⥤ Hypercover (X.obj s) where
  obj V := V.row s
  map φ := ⟨φ.down.app s⟩
  map_id _ := rfl
  map_comp _ _ := rfl

namespace Coextension

variable (U : Hypercover (X.obj s)) (V : SimplicialHypercover X)

/-- Evaluation after transposition recovers the original map to one row. -/
theorem lift_counit (φ : (V.row s).Hom U (𝟙 (X.obj s))) (n : ℕ) :
    ((lift X s U V φ).app s).app n trivial ≫ (counit X s U).app n trivial =
      φ.app n trivial := by
  change (liftRow X s U V φ s).app n trivial ≫ (proj X s U (𝟙 s)).app n trivial = _
  rw [liftRow_proj, V.map_id, Category.id_comp]

/-- A map into the coextension is recovered from its component over the identity. -/
theorem lift_unique (φ : V.Hom (coextend X s U) (𝟙 X)) :
    lift X s U V (((φ.app s).comp (counit X s U)).changeBase (Category.id_comp _)) = φ := by
  apply Hom.ext
  funext t
  apply EtaleDiagram.Hom.ext
  funext n hn
  let ψ := ((φ.app s).comp (counit X s U)).changeBase (Category.id_comp _)
  let θ : (V.row t).Hom (row X s U t) (𝟙 _) := φ.app t
  change (liftRow X s U V ψ t).app n trivial = θ.app n trivial
  apply hom_ext X s U
  · rw [EtaleDiagram.Hom.w, EtaleDiagram.Hom.w]
  intro a
  rw [liftRow_proj]
  change (V.map a).app n trivial ≫ (φ.app s).app n trivial ≫
    (counit X s U).app n trivial = _
  rw [φ.naturality_assoc]
  change θ.app n trivial ≫ (operator X s U a).app n trivial ≫
    (proj X s U (𝟙 s)).app n trivial = _
  rw [operator_proj, Category.comp_id]

/-- The bijection between morphisms to one row and morphisms to the coextension. -/
def equiv : ((evaluate X s).obj V ⟶ U) ≃ (V ⟶ coextend X s U) where
  toFun φ := ⟨lift X s U V φ.down⟩
  invFun ψ := (evaluate X s).map ψ ≫ ⟨counit X s U⟩
  left_inv φ := ULift.ext (EtaleDiagram.Hom.ext
    (funext fun n => funext fun _ => lift_counit X s U V φ.down n))
  right_inv ψ := ULift.ext (lift_unique X s U V ψ.down)

theorem equiv_natural (V' : SimplicialHypercover X) (f : V' ⟶ V)
    (g : (evaluate X s).obj V ⟶ U) :
    equiv X s U V' ((evaluate X s).map f ≫ g) = f ≫ equiv X s U V g := by
  apply (equiv X s U V').symm.injective
  rw [Equiv.symm_apply_apply]
  change _ = (evaluate X s).map (f ≫ equiv X s U V g) ≫ ⟨counit X s U⟩
  rw [CategoryTheory.Functor.map_comp, Category.assoc]
  exact congrArg ((evaluate X s).map f ≫ ·) ((equiv X s U V).symm_apply_apply g).symm

end Coextension

/-- The coextension functor from the selected row. -/
def coextension : Hypercover (X.obj s) ⥤ SimplicialHypercover X :=
  Adjunction.rightAdjointOfEquiv (F := evaluate X s) (G_obj := coextend X s)
    (fun V U => Coextension.equiv X s U V)
    (fun V' V U f g => Coextension.equiv_natural X s U V V' f g)

/-- Evaluation at a row is left adjoint to coextension. -/
def evaluationAdjunction : evaluate X s ⊣ coextension X s :=
  Adjunction.adjunctionOfEquivRight (F := evaluate X s) (G_obj := coextend X s)
    (fun V U => Coextension.equiv X s U V)
    (fun V' V U f g => Coextension.equiv_natural X s U V V' f g)

end SimplicialHypercover

end EtaleHomotopy
