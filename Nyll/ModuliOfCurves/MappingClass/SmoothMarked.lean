/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.MappingClass.Marked
public import Nyll.ModuliOfCurves.MappingClass.Metrics
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Marked diffeomorphisms and their action on tangent vectors

The conditions on the labels and on orientation are inherited from the
subgroup of marked homeomorphisms. The tangent maps compose by the chain
rule, including on nontrivial tangent bundles.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.MappingClass

open scoped Manifold ContDiff

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace Plane X] {ι : Type v}
  (m : ι ↪ X)

/-- Orientation preserving diffeomorphisms fixing each label. -/
def smooth : Subgroup (marked m) where
  carrier := {a | ContMDiff model model ∞ a.val ∧ ContMDiff model model ∞ a.val.symm}
  one_mem' := ⟨contMDiff_id, contMDiff_id⟩
  mul_mem' ha hb := ⟨ha.1.comp hb.1, hb.2.comp ha.2⟩
  inv_mem' ha := ⟨ha.2, ha.1⟩

variable {m}

/-- The action on points of the surface. -/
abbrev diffeo (a : smooth m) : X ≃ₜ X := a.val.val

theorem diffeo_smooth (a : smooth m) : ContMDiff model model ∞ (diffeo a) :=
  a.property.1

theorem diffeo_marking (a : smooth m) (i : ι) : diffeo a (m i) = m i :=
  a.val.property.2 i

/-- The induced action on tangent vectors. -/
abbrev tangent (a : smooth m) := tangentMap model model (diffeo a)

theorem tangent_smooth [IsManifold model ∞ X] (a : smooth m) :
    ContMDiff (model.prod model) (model.prod model) ∞ (tangent a) :=
  (diffeo_smooth a).contMDiff_tangentMap
    (WithTop.coe_le_coe.mpr (show (⊤ : ℕ∞) + 1 ≤ ⊤ from le_top))

@[simp]
theorem tangent_one : tangent (1 : smooth m) = id :=
  tangentMap_id

theorem tangent_mul (a b : smooth m) : tangent (a * b) = tangent a ∘ tangent b :=
  have h : ∞ ≠ 0 := (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 0)).ne'
  tangentMap_comp ((diffeo_smooth a).mdifferentiable h) ((diffeo_smooth b).mdifferentiable h)

theorem tangent_injective (a : smooth m) : Function.Injective (tangent a) := by
  apply Function.LeftInverse.injective (g := tangent a⁻¹)
  intro v
  change (tangent a⁻¹ ∘ tangent a) v = v
  rw [← tangent_mul, inv_mul_cancel, tangent_one]
  rfl

theorem derivative_injective (a : smooth m) (x : X) :
    Function.Injective (mfderiv model model (diffeo a) x) := by
  intro v w h
  have he : tangent a ⟨x, v⟩ = tangent a ⟨x, w⟩ :=
    congrArg (fun u => (⟨diffeo a x, u⟩ : TangentBundle model X)) h
  exact Bundle.TotalSpace.mk_injective x (tangent_injective a he)

end Nyll.ModuliOfCurves.MappingClass
