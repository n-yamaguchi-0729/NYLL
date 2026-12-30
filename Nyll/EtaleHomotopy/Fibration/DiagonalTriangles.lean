/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.DiagonalInclusions

/-!
# Two triangles associated to a diagonal edge

A bisimplex of bidegree `(1,1)` determines two diagonal triangles by
applying different degeneracies in the two directions. Their shared
long edge is the original bisimplex, and their short edges are obtained
from horizontal and vertical faces.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite SimplexCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy.SimplicialHypercover

variable {X : SimplicialObject Scheme.{u}} (U : SimplicialHypercover X)

/-- Use two simplex operators of the same bidegrees to act on the diagonal. -/
def jointMap {m n : ℕ} (a b : ⦋m⦌ ⟶ ⦋n⦌) :
    U.diagonal _⦋n⦌ ⟶ U.diagonal _⦋m⦌ :=
  (U.map a.op).app n trivial ≫ (U.row (op ⦋m⦌)).map b trivial trivial

/-- A diagonal face acts on both operators. -/
theorem jointMap_face {n : ℕ} (a b : ⦋2⦌ ⟶ ⦋n⦌) (i : Fin 3) :
    U.jointMap a b ≫ U.diagonal.δ i = U.jointMap (δ i ≫ a) (δ i ≫ b) := by
  change ((U.map a.op).app n trivial ≫ (U.row (op ⦋2⦌)).map b trivial trivial) ≫
    (U.map (δ i).op).app 2 trivial ≫ (U.row (op ⦋1⦌)).map (δ i) trivial trivial = _
  rw [Category.assoc, (U.map (δ i).op).naturality_assoc]
  unfold jointMap
  erw [op_comp, U.map_comp, (U.row (op ⦋1⦌)).map_comp (δ i) b trivial trivial trivial,
    Category.assoc]
  rfl

private theorem jointMap_id :
    U.jointMap (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) = 𝟙 (U.diagonal _⦋1⦌) := by
  unfold jointMap
  erw [op_id, U.map_id, Category.id_comp, (U.row (op ⦋1⦌)).map_id]
  rfl

private theorem jointMap_vertical (i : Fin 2) :
    U.jointMap (σ (0 : Fin 1) ≫ δ i) (𝟙 ⦋1⦌) = U.horizontalFace i ≫ U.verticalIn.app (op ⦋1⦌) := by
  unfold jointMap
  erw [op_comp, U.map_comp, (U.row (op ⦋1⦌)).map_id, Category.comp_id,
    Subsingleton.elim (σ (0 : Fin 1)) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)]
  rfl

private theorem jointMap_horizontal (i : Fin 2) :
    U.jointMap (𝟙 ⦋1⦌) (σ (0 : Fin 1) ≫ δ i) = U.verticalFace i ≫ U.horizontalIn.app (op ⦋1⦌) := by
  unfold jointMap
  erw [op_id, U.map_id, Category.id_comp,
    (U.row (op ⦋1⦌)).map_comp (σ (0 : Fin 1)) (δ i) trivial trivial trivial,
    Subsingleton.elim (σ (0 : Fin 1)) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)]
  rfl

private theorem first_last :
    δ 0 ≫ σ (1 : Fin 2) = σ (0 : Fin 1) ≫ δ 0 :=
  δ_comp_σ_of_le (show (0 : Fin 2) ≤ (0 : Fin 1).castSucc from le_rfl)

private theorem last_first :
    δ 2 ≫ σ (0 : Fin 2) = σ (0 : Fin 1) ≫ δ 1 :=
  δ_comp_σ_of_gt (show (0 : Fin 1).castSucc < (1 : Fin 2) by decide)

/-- The first triangle has its final edge in the horizontal direction. -/
theorem triangle_hv_zero :
    U.jointMap (σ 0) (σ (1 : Fin 2)) ≫ U.diagonal.δ 0 =
      U.verticalFace 0 ≫ U.horizontalIn.app (op ⦋1⦌) := by
  rw [jointMap_face, first_last, δ_comp_σ_self' (show (0 : Fin 3) = (0 : Fin 2).castSucc by rfl)]
  exact U.jointMap_horizontal _

/-- The diagonal edge is the long edge of the first triangle. -/
theorem triangle_hv_one :
    U.jointMap (σ 0) (σ (1 : Fin 2)) ≫ U.diagonal.δ 1 = 𝟙 _ := by
  rw [jointMap_face, δ_comp_σ_succ' (show (1 : Fin 3) = (0 : Fin 2).succ by rfl),
    δ_comp_σ_self' (show (1 : Fin 3) = (1 : Fin 2).castSucc by rfl)]
  exact U.jointMap_id

/-- The initial edge of the first triangle is vertical. -/
theorem triangle_hv_two :
    U.jointMap (σ 0) (σ (1 : Fin 2)) ≫ U.diagonal.δ 2 =
      U.horizontalFace 1 ≫ U.verticalIn.app (op ⦋1⦌) := by
  rw [jointMap_face, last_first, δ_comp_σ_succ' (show (2 : Fin 3) = (1 : Fin 2).succ by rfl)]
  exact U.jointMap_vertical _

/-- The final edge of the second triangle is vertical. -/
theorem triangle_vh_zero :
    U.jointMap (σ (1 : Fin 2)) (σ 0) ≫ U.diagonal.δ 0 =
      U.horizontalFace 0 ≫ U.verticalIn.app (op ⦋1⦌) := by
  rw [jointMap_face, first_last, δ_comp_σ_self' (show (0 : Fin 3) = (0 : Fin 2).castSucc by rfl)]
  exact U.jointMap_vertical _

/-- The diagonal edge is the long edge of the second triangle. -/
theorem triangle_vh_one :
    U.jointMap (σ (1 : Fin 2)) (σ 0) ≫ U.diagonal.δ 1 = 𝟙 _ := by
  rw [jointMap_face, δ_comp_σ_succ' (show (1 : Fin 3) = (0 : Fin 2).succ by rfl),
    δ_comp_σ_self' (show (1 : Fin 3) = (1 : Fin 2).castSucc by rfl)]
  exact U.jointMap_id

/-- The second triangle has its initial edge in the horizontal direction. -/
theorem triangle_vh_two :
    U.jointMap (σ (1 : Fin 2)) (σ 0) ≫ U.diagonal.δ 2 =
      U.verticalFace 1 ≫ U.horizontalIn.app (op ⦋1⦌) := by
  rw [jointMap_face, last_first, δ_comp_σ_succ' (show (2 : Fin 3) = (1 : Fin 2).succ by rfl)]
  exact U.jointMap_horizontal _

end EtaleHomotopy.SimplicialHypercover
