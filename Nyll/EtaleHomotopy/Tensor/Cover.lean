/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Marked
public import Nyll.EtaleHomotopy.Tensor.Components

/-!
# Marked lifts on a disjoint union of copies

Transport along the identification of the base with the coproduct.
The inclusions preserve marked points, and it suffices to check any
other map out of the coproduct on these inclusions.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace PointFamily

/-- Transport geometric points across an isomorphism of schemes. -/
def isoEquiv (P : PointFamily.{u}) {X Y : Scheme.{u}} (e : X ≅ Y) : P.Point X ≃ P.Point Y where
  toFun := P.map e.hom
  invFun := P.map e.inv
  left_inv x := by rw [← P.map_comp, e.hom_inv_id, P.map_id]
  right_inv y := by rw [← P.map_comp, e.inv_hom_id, P.map_id]

end PointFamily

namespace RigidCover

variable {P : PointFamily.{u}} {U X Y : Scheme.{u}} {B : Type u}
  {p : U ⟶ X} {q : Copies U B ⟶ Y}
  (a : RigidCover P p) (e : Copies X B ≅ Y)
  (h : ∀ b, Copies.ι U b ≫ q = p ≫ Copies.ι X b ≫ e.hom)

/-- The marked lift over a labelled copy. -/
def copyLift {i : P.ι} (y : P.spec i ⟶ Y) : P.spec i ⟶ Copies U B :=
  let v := (Copies.homEquiv (P.spec i) X B).symm (y ≫ e.inv)
  a.lift v.1 ≫ Copies.ι U v.2

@[reassoc (attr := simp)]
theorem copyLift_ι {i : P.ι} (x : P.spec i ⟶ X) (b : B) :
    a.copyLift e (x ≫ Copies.ι X b ≫ e.hom) = a.lift x ≫ Copies.ι U b := by
  unfold copyLift
  rw [Category.assoc, Category.assoc, e.hom_inv_id, Category.comp_id]
  exact congrArg (fun v => a.lift v.1 ≫ Copies.ι U v.2)
    ((Copies.homEquiv (P.spec i) X B).symm_apply_apply (x, b))

theorem copyLift_bijective : Function.Bijective fun y : P.Point Y =>
    ConnectedComponents.mk (a.copyLift e y.2 (P.pt y.1)) := by
  let E := (Copies.pointEquiv P X B).trans (P.isoEquiv e)
  let F := (a.componentEquiv.prodCongr (Equiv.refl B)).trans (Copies.componentEquiv U B)
  suffices (fun y : P.Point Y => ConnectedComponents.mk (a.copyLift e y.2 (P.pt y.1))) ∘ E = F by
    exact (Function.Bijective.of_comp_iff _ E.bijective).mp (this.symm ▸ F.bijective)
  funext y
  obtain ⟨⟨i, x⟩, b⟩ := y
  change ConnectedComponents.mk (a.copyLift e ((x ≫ Copies.ι X b) ≫ e.hom) (P.pt i)) = _
  rw [Category.assoc, copyLift_ι]
  rfl

include h

private theorem copies_eq : q = Copies.repeatMap B p ≫ e.hom := by
  apply Copies.hom_ext
  intro b
  rw [Copies.repeatMap, Copies.ι_map_assoc, h]
  rfl

/-- Rigid structure on the labelled copies, with the base written up to isomorphism. -/
def copies : RigidCover P q where
  etale := by
    have := a.etale
    rw [copies_eq e h]
    infer_instance
  separated := by
    have := a.separated
    rw [copies_eq e h]
    infer_instance
  lift y := a.copyLift e y
  lift_comp {i} y := by
    obtain ⟨b, x, hx⟩ := Copies.exists_factor (y ≫ e.inv)
    have hy : y = x ≫ Copies.ι X b ≫ e.hom := by rw [← Category.assoc, hx, Category.assoc,
      e.inv_hom_id, Category.comp_id]
    rw [hy, copyLift_ι, Category.assoc, h, a.lift_comp_assoc]
  bijective := a.copyLift_bijective e

/-- Each inclusion of a copy preserves the markings. -/
theorem preserves_ι (b : B) : a.Preserves (a.copies e h) (Copies.ι U b) := by
  intro i x
  rw [h, a.lift_comp_assoc]
  exact (a.copyLift_ι e x b).symm

/-- Check preservation on each copy separately. -/
theorem preserves_desc {V Z : Scheme.{u}} {r : V ⟶ Z} (c : RigidCover P r)
    (g : Copies U B ⟶ V) (hg : ∀ b, a.Preserves c (Copies.ι U b ≫ g)) :
    (a.copies e h).Preserves c g := by
  intro i y
  obtain ⟨b, x, hx⟩ := Copies.exists_factor (y ≫ e.inv)
  have hy : y = x ≫ Copies.ι X b ≫ e.hom := by rw [← Category.assoc, hx, Category.assoc,
    e.inv_hom_id, Category.comp_id]
  change a.copyLift e y ≫ g = c.lift (a.copyLift e y ≫ g ≫ r)
  rw [hy, copyLift_ι, Category.assoc, Category.assoc]
  exact hg b x

end RigidCover

end EtaleHomotopy
