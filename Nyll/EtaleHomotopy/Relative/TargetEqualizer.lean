/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.TargetLift
public import Nyll.EtaleHomotopy.Relative.TargetHomotopy

/-!
# Equalizers up to stationary homotopy

After equalizing the index arrows, the relative path object provides
a special source refinement over the same index. The resulting homotopy
represents equality in the quotient category over the target diagram.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe v w u

namespace EtaleHomotopy.RelativeSystem

open SpecialHypercover.Stationary

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y}
  {I : Type w} [Category.{v} I] {D : I ⥤ SpecialHypercover (x ≫ f)}
  {U V : RelativeSystem D} (a b : U ⟶ V)

/-- For parallel arrows over the same index map, a stationary homotopy
exists after a special refinement over the identity. -/
theorem exists_equalizer_over (e : a.index = b.index) :
    ∃ (E : RelativeSystem D) (k : E ⟶ U), IsIso k.index ∧
      Nonempty (Homotopy (k ≫ a) (k ≫ b)) := by
  have h : ∀ n, a.source.map.down.app n trivial ≫ V.map.app n trivial =
      b.source.map.down.app n trivial ≫ V.map.app n trivial := by
    intro n
    rw [a.square.w, b.square.w, e]
  let p := SpecialHypercover.Stationary.projection V.map V.special a.source b.source h
  refine ⟨U.refineSource p, U.sourceMap p, inferInstanceAs (IsIso (𝟙 U.index)), ⟨?_⟩⟩
  exact ⟨congrArg (𝟙 U.index ≫ ·) e, homotopy V.map V.special a.source b.source h,
    homotopy_stationary V.map V.special a.source b.source h⟩

/-- In a cofiltered system of targets every pair becomes homotopic over the
index after a further refinement. -/
theorem exists_equalizer [IsCofilteredOrEmpty I] :
    ∃ (E : RelativeSystem D) (k : E ⟶ U), Nonempty (Homotopy (k ≫ a) (k ≫ b)) := by
  obtain ⟨i, r, h⟩ := IsCofilteredOrEmpty.cone_maps a.index b.index
  obtain ⟨E, k, _, hk⟩ := exists_equalizer_over (U.pullMap r ≫ a) (U.pullMap r ≫ b) h
  refine ⟨E, k ≫ U.pullMap r, ?_⟩
  rw [Category.assoc, Category.assoc]
  exact hk

end EtaleHomotopy.RelativeSystem
