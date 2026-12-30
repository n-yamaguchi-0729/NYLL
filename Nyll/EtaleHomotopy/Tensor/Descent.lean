/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Tensor.Rigid

/-!
# Maps out of a disjoint union of rigid diagrams

Giving such a map is equivalent to giving independent maps on each
copy over the corresponding restrictions of the base map.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace RigidDiagram

variable {P : PointFamily.{u}} {X Y : Scheme.{u}} {B : Type u}
  {I : ℕ → Prop} [Downward I] {U : RigidDiagram P X I} {V : RigidDiagram P Y I}
  {f : Copies X B ⟶ Y}

/-- Glue a family of maps of rigid diagrams. -/
def descCopies (φ : ∀ b : B, U.Hom V (Copies.ι X b ≫ f)) : (U.copies B).Hom V f where
  app n hn := Copies.desc fun b => (φ b).app n hn
  w n hn := by
    change Copies.desc _ ≫ V.π n hn = Copies.repeatMap B (U.π n hn) ≫ f
    apply Copies.hom_ext
    intro b
    rw [Copies.repeatMap, Copies.ι_map_assoc, Copies.desc, Copies.ι, Sigma.ι_comp_desc_assoc,
      (φ b).w]
    rfl
  naturality a hm hn := by
    change Copies.repeatMap B (U.map a hm hn) ≫ Copies.desc _ = Copies.desc _ ≫ V.map a hm hn
    apply Copies.hom_ext
    intro b
    rw [Copies.repeatMap, Copies.ι_map_assoc, Copies.desc, Copies.desc,
      Copies.ι, Copies.ι, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc]
    exact (φ b).naturality a hm hn
  preserves n hn := by
    apply U.preserves_copies
    intro b
    rw [Copies.ι, Copies.desc, Sigma.ι_comp_desc]
    exact (φ b).preserves n hn

/-- The coproduct property with the base map fixed. -/
def homCopiesEquiv (U : RigidDiagram P X I) (V : RigidDiagram P Y I) (f : Copies X B ⟶ Y) :
    (U.copies B).Hom V f ≃ ∀ b, U.Hom V (Copies.ι X b ≫ f) where
  toFun φ b := (U.inclusion b).comp φ
  invFun := descCopies
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

end RigidDiagram

end EtaleHomotopy
