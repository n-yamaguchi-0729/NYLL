/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Adjunction
public import Nyll.EtaleHomotopy.Whitehead.SingularUnit
public import Nyll.EtaleHomotopy.Whitehead.SkeletonLifting

/-!
# A diagonal with values in a truncated model

Pass from the topological lift over a skeleton to a diagonal into the
coskeleton. Both singular units at the coarser stage are invertible
on pointed homotopy classes, so the extra singular realization can be
removed from both triangles.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe w t u v z

namespace EtaleHomotopy.Whitehead

private theorem remove_units {C : Type z} [Category.{v} C] {A B X Y U V : C}
    {F : C ⥤ C} (η : 𝟭 C ⟶ F)
    (i : A ⟶ B) (j : X ⟶ Y) (a : A ⟶ X) (b : B ⟶ Y)
    (x : X ⟶ U) (y : Y ⟶ V) (k : U ⟶ V) [IsIso x] [IsIso y]
    (h : j ≫ y = x ≫ k) (m : B ⟶ F.obj U)
    (ha : i ≫ m = a ≫ x ≫ η.app U) (hb : m ≫ F.map k = b ≫ y ≫ η.app V) :
    ∃ l : B ⟶ F.obj X, i ≫ l = a ≫ η.app X ∧ l ≫ F.map j = b ≫ η.app Y := by
  have hx : x ≫ η.app U = η.app X ≫ F.map x := η.naturality x
  have hy : y ≫ η.app V = η.app Y ≫ F.map y := η.naturality y
  refine ⟨m ≫ inv (F.map x), ?_, ?_⟩
  · rw [← Category.assoc, ha, hx, Category.assoc, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  · apply (cancel_mono (F.map y)).mp
    rw [Category.assoc, ← F.map_comp, h, F.map_comp, Category.assoc, IsIso.inv_hom_id_assoc,
      hb, hy, Category.assoc]

namespace Stage

open Coskeleton PointedSSet HomotopyCategory

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}} {f : P ⟶ Q} (r : Stage f)

/-- A diagonal into the coskeleton at a chosen refinement. -/
def TruncatedDiagonal (n : ℕ) : Prop :=
  ∃ (s : Stage f) (d : Refinement s r)
    (m : quotient.obj s.B ⟶ (coskeleton n).obj (quotient.obj r.X)),
    quotient.map s.inc ≫ m = quotient.map d.src ≫ (toCoskeleton n).app (quotient.obj r.X) ∧
    m ≫ (coskeleton n).map (quotient.map r.inc) =
      quotient.map d.tgt ≫ (toCoskeleton n).app (quotient.obj r.B)

theorem truncatedDiagonal (h : ProHoPointedSSet.HomotopyGroupEquivalence f) (n : ℕ) :
    r.TruncatedDiagonal n := by
  obtain ⟨s, d, c, b, hc, e, H⟩ := r.exists_skeleton_lift h (n + 1)
  obtain ⟨m, hm, hm'⟩ := diagonal_of_skeleton s.inc r.inc d.src d.tgt n c hc b e H
  have := r.source_unit
  have := r.target_unit
  refine ⟨s, d, remove_units (toCoskeleton n) (quotient.map s.inc) (quotient.map r.inc)
    (quotient.map d.src) (quotient.map d.tgt) (quotient.map (singularUnit.app r.X))
    (quotient.map (singularUnit.app r.B)) (quotient.map (singularRealization.map r.inc))
    ?_ m ?_ ?_⟩
  · rw [← quotient.map_comp, ← quotient.map_comp]
    exact congrArg quotient.map (singularUnit.naturality r.inc)
  · exact hm.trans ((quotient.map_comp _ _).trans
      (congrArg (fun g ↦ quotient.map d.src ≫ g) (quotient.map_comp _ _)))
  · exact hm'.trans ((quotient.map_comp _ _).trans
      (congrArg (fun g ↦ quotient.map d.tgt ≫ g) (quotient.map_comp _ _)))

end Stage

end EtaleHomotopy.Whitehead
