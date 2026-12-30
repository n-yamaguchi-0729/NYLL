/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.MappingClass.SmoothMarked
public import Nyll.ModuliOfCurves.MappingClass.Weyl
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Changes of marking and of representative metric

A change of marking transports the scale function by its inverse.
The resulting semidirect product acts on metrics by inverse pullback
followed by the conformal change.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.MappingClass

open scoped Manifold ContDiff

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace Plane X]
  {ι : Type v} {m : ι ↪ X}

/-- Transport a conformal factor by a change of marking. -/
def transportScale (a : smooth m) (f : weyl X) : weyl X :=
  ⟨fun x => f.val (diffeo a⁻¹ x), (scale_smooth f).comp (diffeo_smooth a⁻¹),
    fun x => scale_pos f (diffeo a⁻¹ x)⟩

variable (m)

/-- Action on the group of positive functions. -/
def onScales : smooth m →* MulAut (weyl X) where
  toFun a :=
    { toFun := transportScale a
      invFun := transportScale a⁻¹
      left_inv f := weyl_ext fun x => by
        change scale f (diffeo a⁻¹ (diffeo (a⁻¹)⁻¹ x)) = scale f x
        rw [inv_inv]
        exact congrArg (scale f) ((diffeo a).symm_apply_apply x)
      right_inv f := weyl_ext fun x => by
        change scale f (diffeo (a⁻¹)⁻¹ (diffeo a⁻¹ x)) = scale f x
        rw [inv_inv]
        exact congrArg (scale f) ((diffeo a).apply_symm_apply x)
      map_mul' _ _ := rfl }
  map_one' := by
    apply MulEquiv.ext
    intro f
    rfl
  map_mul' a b := by
    apply MulEquiv.ext
    intro f
    rfl

/-- The group presenting conformal structures up to marked diffeomorphism. -/
abbrev Changes := weyl X ⋊[onScales m] smooth m

variable {m}

theorem scale_mul_left (a b : Changes m) (x : X) :
    scale (a * b).left x = scale a.left x * scale b.left (diffeo a.right⁻¹ x) := rfl

end Nyll.ModuliOfCurves.MappingClass
