/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Vertices

/-!
# A rigid covering as a one-level rigid diagram

The matching scheme in degree zero is canonically isomorphic to the base.
Here we transport the marks across that isomorphism in the reverse direction
to prescribe the vertices of a rigid hypercover.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace RigidDiagram

variable {P : PointFamily.{u}} {X Z B : Scheme.{u}} {p : B ⟶ X}

/-- The rigid covering of the empty matching scheme coming from an actual
rigid covering of the base. -/
def coverOfVertex {I : ℕ → Prop} [Downward I] (U : EtaleDiagram X I) (h : I 0)
    (a : RigidCover P (U.π 0 h)) : RigidCover P (U.comparison 0 h) where
  etale := inferInstance
  separated := by
    have : IsSeparated (U.comparison 0 h ≫ (U.prior 0 h).matchingπ) := by
      rw [U.comparison_π]
      exact a.separated
    exact IsSeparated.of_comp _ (U.prior 0 h).matchingπ
  lift x := a.lift (x ≫ (U.prior 0 h).matchingπ)
  lift_comp x := by
    apply (cancel_mono (U.prior 0 h).matchingπ).mp
    rw [Category.assoc, U.comparison_π, a.lift_comp]
  bijective := by
    let e : P.Point (U.prior 0 h).matching ≃ P.Point X :=
      Equiv.sigmaCongrRight fun _ => (U.prior 0 h).matchingZeroIso.homToEquiv
    exact a.bijective.comp e.bijective

/-- The diagram consisting solely of the vertex scheme. -/
def vertexDiagram (a : RigidCover P p) : EtaleDiagram X (belowDegree 1) where
  obj _ _ := B
  π _ _ := p
  etale _ _ := a.etale
  map _ _ _ := 𝟙 B
  map_π _ _ _ := Category.id_comp _
  map_id _ _ := rfl
  map_comp _ _ _ _ _ := (Category.id_comp _).symm

/-- The one-level rigid diagram of a rigid covering. -/
def vertexStage (a : RigidCover P p) : RigidDiagram P X (belowDegree 1) where
  toEtaleDiagram := vertexDiagram a
  cover
    | 0, h => coverOfVertex (vertexDiagram a) h a
    | n + 1, h => False.elim (Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ h))

private theorem vertexStage_lift (a : RigidCover P p) {i : P.ι} (x : P.spec i ⟶ X) :
    ((vertexStage a).vertexCover (Nat.zero_lt_one)).lift x = a.lift x := by
  let e := ((vertexDiagram a).prior 0 Nat.zero_lt_one).matchingZeroIso
  change a.lift ((x ≫ e.inv) ≫ e.hom) = a.lift x
  rw [Category.assoc, e.inv_hom_id, Category.comp_id]

/-- The original covering is the vertex covering of its one-level diagram. -/
theorem vertexStage_proj (a : RigidCover P p) :
    ((vertexStage a).vertexCover Nat.zero_lt_one).IsHom a (𝟙 X) (𝟙 B) := by
  constructor
  · exact (Category.id_comp p).trans (Category.comp_id p).symm
  · intro i x
    rw [Category.comp_id]
    exact (Category.comp_id _).trans (vertexStage_lift a x)

/-- The inverse map from the original covering to its encoding. -/
theorem vertexStage_section (a : RigidCover P p) :
    a.IsHom ((vertexStage a).vertexCover Nat.zero_lt_one) (𝟙 X) (𝟙 B) := by
  constructor
  · exact (Category.id_comp p).trans (Category.comp_id p).symm
  · intro i x
    exact ((Category.comp_id (a.lift x)).trans (vertexStage_lift a x).symm).trans
      (congrArg ((vertexStage a).vertexCover Nat.zero_lt_one).lift (Category.comp_id x).symm)

theorem vertexStage_pointed (a : RigidCover P p) : (vertexStage a).Pointed := by
  intro m n b _ hm hn
  obtain rfl := Nat.lt_one_iff.mp hm
  obtain rfl := Nat.lt_one_iff.mp hn
  exact ((vertexStage a).cover 0 Nat.zero_lt_one).preserves_id

/-- Changing from the actual augmentation to the empty matching scheme does
not change what it means to preserve the chosen points. -/
theorem preserves_vertexCover {I : ℕ → Prop} [Downward I] (U : RigidDiagram P X I)
    (h : I 0) : (U.cover 0 h).Preserves (U.vertexCover h) (𝟙 _) := by
  intro i x
  rw [Category.id_comp, Category.comp_id]
  let e := (U.prior 0 h).matchingZeroIso
  change _ = (U.cover 0 h).lift (((U.cover 0 h).lift x ≫ U.π 0 h) ≫ e.inv)
  rw [← U.comparison_π 0 h, (U.cover 0 h).lift_comp_assoc]
  change _ = (U.cover 0 h).lift ((x ≫ e.hom) ≫ e.inv)
  rw [Category.assoc, e.hom_inv_id, Category.comp_id]

/-- Every map to a rigid covering induces a morphism to its one-level diagram. -/
theorem nonempty_hom_vertexStage (a : RigidCover P p)
    (V : RigidDiagram P Z (belowDegree 1)) {f : Z ⟶ X} {g : V.obj 0 Nat.zero_lt_one ⟶ B}
    (hg : (V.vertexCover Nat.zero_lt_one).IsHom a f g) :
    Nonempty (V.Hom (vertexStage a) f) := by
  let k (n : ℕ) (hn : n < 1) : V.obj n hn ⟶ B := by
    obtain rfl := Nat.lt_one_iff.mp hn
    exact g
  have k0 : k 0 Nat.zero_lt_one = g := rfl
  refine ⟨{ app := k, w := ?_, naturality := ?_, preserves := ?_ }⟩
  · intro n hn
    obtain rfl := Nat.lt_one_iff.mp hn
    exact hg.comm
  · intro m n b hm hn
    obtain rfl := Nat.lt_one_iff.mp hm
    obtain rfl := Nat.lt_one_iff.mp hn
    rw [Subsingleton.elim b (𝟙 _), V.map_id, (vertexStage a).map_id]
    exact (Category.id_comp g).trans (Category.comp_id g).symm
  · intro n hn
    obtain rfl := Nat.lt_one_iff.mp hn
    have e : (V.cover 0 hn).Preserves a g :=
      RigidCover.Preserves.trans_left (V.preserves_vertexCover Nat.zero_lt_one) hg.preserves
    intro i x
    change _ ≫ k 0 _ = a.lift ((_ ≫ k 0 _ ≫ (vertexDiagram a).comparison 0 _) ≫
      ((vertexDiagram a).prior 0 _).matchingπ)
    erw [k0, Category.assoc, Category.assoc, EtaleDiagram.comparison_π]
    exact e x

end RigidDiagram

end EtaleHomotopy
