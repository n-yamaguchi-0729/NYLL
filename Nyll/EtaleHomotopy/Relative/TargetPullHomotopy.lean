/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.TargetHomotopy
public import Nyll.EtaleHomotopy.Relative.TargetLift

/-!
# Lifting a stationary homotopy through a Cartesian arrow

The ordinary universal property of the pullbacks of schemes applies
to every time slice of the homotopy. It lifts the homotopy while keeping
the new target fixed, including the marking.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Simplicial

universe v w u

namespace EtaleHomotopy.RelativeSystem

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y}
  {I : Type w} [Category.{v} I] {D : I ⥤ SpecialHypercover (x ≫ f)}
  {U W : RelativeSystem D} {i : I} (r : i ⟶ U.index) {a b : W ⟶ U.pull r}
  (H : Homotopy (a ≫ U.pullMap r) (b ≫ U.pullMap r))

/-- The pairing of the original homotopy with the fixed target arrow. -/
def pullCylinder (n : ℕ) (d : ⦋n⦌ ⟶ ⦋1⦌) :
    W.source.cover.obj n trivial ⟶ (U.pull r).source.cover.obj n trivial :=
  (U.isPullback_pullMap r n).lift (H.source.hom.app n d)
    (a.source.map.down.app n trivial ≫ (U.pull r).map.app n trivial) (by
      rw [H.stationary]
      change (a.source.map.down.app n trivial ≫ (U.pullMap r).source.map.down.app n trivial) ≫
        U.map.app n trivial = (a.source.map.down.app n trivial ≫ (U.pull r).map.app n trivial) ≫
          (D.map (U.pullMap r).index).map.down.app n trivial
      rw [Category.assoc, Category.assoc, (U.pullMap r).square.w])

@[reassoc]
theorem pullCylinder_fst (n : ℕ) (d : ⦋n⦌ ⟶ ⦋1⦌) :
    pullCylinder r H n d ≫ (U.pullMap r).source.map.down.app n trivial = H.source.hom.app n d :=
  IsPullback.lift_fst _ _ _ _

@[reassoc]
theorem pullCylinder_snd (n : ℕ) (d : ⦋n⦌ ⟶ ⦋1⦌) :
    pullCylinder r H n d ≫ (U.pull r).map.app n trivial =
      a.source.map.down.app n trivial ≫ (U.pull r).map.app n trivial :=
  IsPullback.lift_snd _ _ _ _

/-- Naturality of the lifted homotopy in every simplicial direction. -/
theorem pullCylinder_naturality {m n : ℕ} (c : ⦋m⦌ ⟶ ⦋n⦌) (d : ⦋n⦌ ⟶ ⦋1⦌) :
    W.source.cover.map c trivial trivial ≫ pullCylinder r H m (c ≫ d) =
      pullCylinder r H n d ≫ (U.pull r).source.cover.map c trivial trivial := by
  apply (U.isPullback_pullMap r m).hom_ext
  · rw [Category.assoc, pullCylinder_fst, Category.assoc, EtaleDiagram.Hom.naturality,
      pullCylinder_fst_assoc, H.source.hom.naturality]
  · rw [Category.assoc, pullCylinder_snd, Category.assoc, EtaleDiagram.Hom.naturality,
      pullCylinder_snd_assoc, EtaleDiagram.Hom.naturality_assoc, EtaleDiagram.Hom.naturality]

/-- Lifting a homotopy over an arrow of indices through a Cartesian refinement. -/
def pullHomotopy (e : a.index = b.index) : Homotopy a b where
  index := e
  source :=
    { hom :=
        { app := pullCylinder r H
          w n d := by
            rw [← Category.comp_id ((U.pull r).source.cover.π n trivial),
              ← (U.pullMap r).source.map.down.w, pullCylinder_fst_assoc, H.source.hom.w]
          naturality := pullCylinder_naturality r H
          zero n := by
            apply (U.isPullback_pullMap r n).hom_ext
            · rw [pullCylinder_fst, H.source.hom.zero]
              rfl
            · exact pullCylinder_snd r H _ _
          one n := by
            apply (U.isPullback_pullMap r n).hom_ext
            · rw [pullCylinder_fst, H.source.hom.one]
              rfl
            · rw [pullCylinder_snd, a.square.w, b.square.w, e] }
      marked n d := by
        apply (U.isPullback_pullMap r n).hom_ext
        · rw [Category.assoc, pullCylinder_fst, H.source.marked,
            SpecialHypercover.map_markedSimplex]
        · rw [Category.assoc, pullCylinder_snd, SpecialHypercover.map_markedSimplex_assoc] }
  stationary := pullCylinder_snd r H

end EtaleHomotopy.RelativeSystem
