/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Grid.Interpolation

/-!
# The edgewise homotopy of the singular realization

The simplexwise interpolation glues to a homotopy of the whole
realization, natural with respect to continuous maps of spaces.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Simplicial SSet unitInterval

universe u

namespace EtaleHomotopy.Grid

open Subdivision

variable (r : ℕ) [NeZero r] (Z : TopCat.{u}) {W : TopCat.{u}}

/-- The simplexwise family of edgewise homotopies. -/
def family : Family (TopCat.toSSet.obj Z) (TopCat.of C(I, |TopCat.toSSet.obj Z|)) where
  app x := ContinuousMap.curry ⟨_, continuous_interpolate r x⟩
  natural f x s := ContinuousMap.ext (interpolate_map r x f s)

/-- The path traced by a point of the singular realization during subdivision. -/
def track (p : |TopCat.toSSet.obj Z|) : C(I, |TopCat.toSSet.obj Z|) :=
  (family r Z).desc p

@[fun_prop]
theorem continuous_track : Continuous (track r Z) := (family r Z).desc.hom.continuous

variable {Z} {n : ℕ}

theorem track_point (x : TopCat.toSSet.obj Z _⦋n⦌) (s : Simplex n) (t : I) :
    track r Z (point x s) t = interpolate r x s t :=
  congrArg (fun f : C(I, |TopCat.toSSet.obj Z|) ↦ f t) ((family r Z).desc_point x s)

theorem track_zero (p : |TopCat.toSSet.obj Z|) : track r Z p 0 = p := by
  obtain ⟨_, x, s, rfl⟩ := exists_point p
  rw [track_point, interpolate_zero]

theorem track_naturality (g : Z ⟶ W) (p : |TopCat.toSSet.obj Z|) (t : I) :
    track r W (SSet.toTop.map (TopCat.toSSet.map g) p) t =
      SSet.toTop.map (TopCat.toSSet.map g) (track r Z p t) := by
  obtain ⟨_, x, s, rfl⟩ := exists_point p
  rw [← point_naturality, track_point, track_point, interpolate_naturality]

end EtaleHomotopy.Grid
