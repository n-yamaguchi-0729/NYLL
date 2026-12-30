/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Cech.Simplicial

/-!
# Horizontal and vertical inclusions into a hypercover diagonal

The zeroth row and the simplicial scheme of vertices each map to the
diagonal by degeneracies in the other direction. Both inclusions are
the identity on vertices and natural in the hypercover.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite SimplexCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy.SimplicialHypercover

variable {X Y : SimplicialObject Scheme.{u}} (U : SimplicialHypercover X)

/-- Include the zeroth row using horizontal degeneracies. -/
def verticalIn : (U.row (op ⦋0⦌)).simplicial ⟶ U.diagonal where
  app s := (U.map (SimplexCategory.const s.unop ⦋0⦌ 0).op).app s.unop.len trivial
  naturality s t a := by
    let p := SimplexCategory.const s.unop ⦋0⦌ 0
    let q := SimplexCategory.const t.unop ⦋0⦌ 0
    change (U.row (op ⦋0⦌)).map a.unop trivial trivial ≫
        (U.map q.op).app t.unop.len trivial =
      (U.map p.op).app s.unop.len trivial ≫ (U.map a).app s.unop.len trivial ≫
        (U.row t).map a.unop trivial trivial
    rw [(U.map q.op).naturality, ← Category.assoc, ← U.map_comp]
    rw [show p.op ≫ a = q.op from Subsingleton.elim _ _]

/-- Include the vertices of each row using vertical degeneracies. -/
def horizontalIn : U.vertices ⟶ U.diagonal where
  app s := (U.row s).map (SimplexCategory.const s.unop ⦋0⦌ 0) trivial trivial
  naturality s t a := by
    let p := SimplexCategory.const s.unop ⦋0⦌ 0
    let q := SimplexCategory.const t.unop ⦋0⦌ 0
    change (U.map a).app 0 trivial ≫ (U.row t).map q trivial trivial =
      (U.row s).map p trivial trivial ≫ (U.map a).app s.unop.len trivial ≫
        (U.row t).map a.unop trivial trivial
    rw [(U.map a).naturality_assoc, ← (U.row t).map_comp a.unop p trivial trivial trivial]
    rw [show a.unop ≫ p = q from Subsingleton.elim _ _]

/-- The vertical inclusion fixes vertices. -/
theorem verticalIn_zero : U.verticalIn.app (op ⦋0⦌) = 𝟙 (U.diagonal _⦋0⦌) := by
  change (U.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app 0 trivial = _
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, U.map_id]
  rfl

/-- The horizontal inclusion fixes vertices. -/
theorem horizontalIn_zero : U.horizontalIn.app (op ⦋0⦌) = 𝟙 (U.diagonal _⦋0⦌) := by
  change (U.row (op ⦋0⦌)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) trivial trivial = _
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _),
    (U.row (op ⦋0⦌)).map_id]
  rfl

/-- A face in the base direction takes a diagonal edge to a vertical edge. -/
abbrev horizontalFace (i : Fin 2) :
    U.diagonal _⦋1⦌ ⟶ (U.row (op ⦋0⦌)).simplicial _⦋1⦌ :=
  (U.map (δ i).op).app 1 trivial

/-- A face in the row direction takes a diagonal edge to a horizontal edge. -/
abbrev verticalFace (i : Fin 2) : U.diagonal _⦋1⦌ ⟶ U.vertices _⦋1⦌ :=
  (U.row (op ⦋1⦌)).map (δ i) trivial trivial

variable {U} {V : SimplicialHypercover Y} {f : X ⟶ Y}

/-- Naturality of the inclusion of the zeroth row. -/
@[reassoc]
theorem Hom.verticalIn (φ : U.Hom V f) :
    U.verticalIn ≫ φ.diagonal = (φ.app (op ⦋0⦌)).simplicial ≫ V.verticalIn := by
  ext s : 1
  exact φ.naturality (SimplexCategory.const s.unop ⦋0⦌ 0).op _

/-- Naturality of the inclusion of the vertices of the rows. -/
@[reassoc]
theorem Hom.horizontalIn (φ : U.Hom V f) :
    U.horizontalIn ≫ φ.diagonal = φ.vertices ≫ V.horizontalIn := by
  ext s : 1
  exact (φ.app s).naturality (SimplexCategory.const s.unop ⦋0⦌ 0) trivial trivial

end EtaleHomotopy.SimplicialHypercover
