/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Path

/-!
# Functoriality of the path scheme

Maps of augmented diagrams over arbitrary base morphisms act on paths
by postcomposition.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace EtaleDiagram

variable {X Y Z : Scheme.{u}} {U : EtaleDiagram X allDegrees}
  {V : EtaleDiagram Y allDegrees} {W : EtaleDiagram Z allDegrees} {f : X ⟶ Y} {g : Y ⟶ Z}

/-- The induced map of path diagrams. -/
def Hom.pathMap (φ : U.Hom V f) : U.path.Hom V.path f where
  app n _ := φ.cotensorMap (prism n)
  w n _ := φ.cotensorMap_π _
  naturality {m n} b _ _ := by
    change U.cotensorRestrict (prism n) (Prism.map b) ≫ φ.cotensorMap (prism m) =
      φ.cotensorMap (prism n) ≫ V.cotensorRestrict (prism n) (Prism.map b)
    apply V.cotensor_ext
    · rw [Category.assoc, Category.assoc, cotensorMap_π, cotensorRestrict_π,
        cotensorRestrict_π_assoc, cotensorMap_π]
    intro l z
    rw [Category.assoc, Category.assoc, cotensorMap_eval, cotensorRestrict_eval,
      cotensorRestrict_eval_assoc, cotensorMap_eval]

@[reassoc (attr := simp)]
theorem Hom.pathMap_eval (φ : U.Hom V f) (n : ℕ) (a : ⦋n⦌ ⟶ ⦋1⦌) :
    φ.pathMap.app n trivial ≫ V.pathEval n a = U.pathEval n a ≫ φ.app n trivial :=
  φ.cotensorMap_eval _ _

@[reassoc (attr := simp)]
theorem Hom.pathMap_endpoint (φ : U.Hom V f) (e : Fin 2) (n : ℕ) :
    φ.pathMap.app n trivial ≫ (V.endpoint e).app n trivial =
      (U.endpoint e).app n trivial ≫ φ.app n trivial :=
  φ.pathMap_eval n (SimplexCategory.const ⦋n⦌ ⦋1⦌ e)

/-- The identity acts trivially on paths. -/
theorem pathMap_id (U : EtaleDiagram X allDegrees) (n : ℕ) :
    U.id.pathMap.app n trivial = 𝟙 _ := by
  change U.id.cotensorMap (prism n) = 𝟙 _
  apply U.cotensor_ext
  · rw [Hom.cotensorMap_π, Category.comp_id, Category.id_comp]
  intro m z
  rw [Hom.cotensorMap_eval, Category.id_comp]
  exact Category.comp_id _

/-- The map on paths respects composition. -/
theorem Hom.pathMap_comp (φ : U.Hom V f) (ψ : V.Hom W g) (n : ℕ) :
    (φ.comp ψ).pathMap.app n trivial = φ.pathMap.app n trivial ≫ ψ.pathMap.app n trivial := by
  change (φ.comp ψ).cotensorMap (prism n) =
    φ.cotensorMap (prism n) ≫ ψ.cotensorMap (prism n)
  apply W.cotensor_ext
  · rw [cotensorMap_π, Category.assoc, cotensorMap_π, cotensorMap_π_assoc]
  intro m z
  rw [cotensorMap_eval, Category.assoc, cotensorMap_eval, cotensorMap_eval_assoc]
  rfl

/-- Changing a base equality does not affect the underlying path map. -/
theorem Hom.pathMap_congr {f' : X ⟶ Y} (φ : U.Hom V f) (ψ : U.Hom V f')
    (e : f = f') (h : ∀ m, φ.app m trivial = ψ.app m trivial) (n : ℕ) :
    φ.pathMap.app n trivial = ψ.pathMap.app n trivial := by
  subst f'
  have : φ = ψ := Hom.ext (funext fun m => funext fun _ => h m)
  rw [this]

end EtaleDiagram

end EtaleHomotopy
