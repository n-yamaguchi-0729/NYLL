/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.MappingClass.Changes

/-!
# The action on Riemannian metrics

Inverse pullback preserves positive definiteness by injectivity of the
derivative. Rescaling by a positive function preserves it as well. For a
fixed transformation the action is continuous for the compact-open
topology by precomposition and multiplication of functions.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.MappingClass

open scoped Manifold ContDiff

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold model ∞ X]
  {ι : Type v} {m : ι ↪ X}

theorem smooth_projection :
    ContMDiff (model.prod model) model ∞ (fun v : TangentBundle model X => v.proj) :=
  Bundle.contMDiff_proj (TangentSpace model (M := X))

/-- Lift the scale factor to the tangent bundle. -/
def multiplier (f : weyl X) : C(TangentBundle model X, ℝ) :=
  ⟨fun v => scale f v.proj, ((scale_smooth f).comp smooth_projection).continuous⟩

/-- The map on vectors as a continuous self-map. -/
def onVectors (a : smooth m) : C(TangentBundle model X, TangentBundle model X) :=
  ⟨tangent a, (tangent_smooth a).continuous⟩

/-- A change of marking followed by a conformal rescaling. -/
def changeMetric (a : Changes m) (q : Metrics X) : Metrics X := by
  refine ⟨multiplier a.left * q.val.comp (onVectors a.right⁻¹),
    ((scale_smooth a.left).comp smooth_projection).smul
      (q.property.1.comp (tangent_smooth a.right⁻¹)), fun x => ?_⟩
  obtain ⟨Q, hQ, e⟩ := q.property.2 (diffeo a.right⁻¹ x)
  let L := mfderiv model model (diffeo a.right⁻¹) x
  refine ⟨scale a.left x • Q.comp L.toLinearMap, ?_, fun v => ?_⟩
  · intro v hv
    exact mul_pos (scale_pos a.left x) (hQ (L v)
      (fun h => hv (derivative_injective a.right⁻¹ x (h.trans L.map_zero.symm))))
  · exact congrArg (scale a.left x * ·) (e (L v))

theorem changeMetric_apply (a : Changes m) (q : Metrics X) (v : TangentBundle model X) :
    (changeMetric a q).val v = scale a.left v.proj * q.val (tangent a.right⁻¹ v) := rfl

instance : MulAction (Changes m) (Metrics X) where
  smul := changeMetric
  one_smul q := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro v
    change 1 * q.val (tangent (1 : smooth m)⁻¹ v) = q.val v
    rw [inv_one, tangent_one, one_mul]
    rfl
  mul_smul a b q := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro v
    change (changeMetric (a * b) q).val v = (changeMetric a (changeMetric b q)).val v
    rw [changeMetric_apply, changeMetric_apply, changeMetric_apply,
      scale_mul_left, SemidirectProduct.mul_right, mul_inv_rev, tangent_mul, mul_assoc]
    rfl

instance : ContinuousConstSMul (Changes m) (Metrics X) where
  continuous_const_smul a := by
    have : LocallyCompactSpace (ModelProd Plane Plane) := (model.prod model).locallyCompactSpace
    have : LocallyCompactSpace (TangentBundle model X) :=
      ChartedSpace.locallyCompactSpace (ModelProd Plane Plane) _
    have hc : Continuous (fun q : Metrics X =>
        multiplier a.left * q.val.comp (onVectors a.right⁻¹)) :=
      continuous_const.mul ((ContinuousMap.continuous_precomp _).comp continuous_subtypeVal)
    exact continuous_induced_rng.mpr hc

end Nyll.ModuliOfCurves.MappingClass
