/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.MappingClass.SmoothMarked

/-!
# The smooth pure mapping class group

Use paths of diffeomorphisms with continuous evaluation of the maps and
their first derivatives, also for the inverses. In particular, the path
of changes of marking acts continuously on metrics in the compact-open
topology. Isotopies fix the labels pointwise at every time.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.MappingClass

open scoped Manifold ContDiff unitInterval

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold model ∞ X]
  {ι : Type v} {m : ι ↪ X}

/-- A family continuous in the compact-open topology for maps and
derivatives in both directions. -/
structure Regular (a : I → smooth m) : Prop where
  /-- Evaluation on points. -/
  base : Continuous fun p : I × X => diffeo (a p.1) p.2
  /-- Evaluation of the inverses. -/
  base_inv : Continuous fun p : I × X => diffeo (a p.1)⁻¹ p.2
  /-- Evaluation on tangent vectors. -/
  deriv : Continuous fun p : I × TangentBundle model X => tangent (a p.1) p.2
  /-- Tangent maps of the inverses. -/
  deriv_inv : Continuous fun p : I × TangentBundle model X => tangent (a p.1)⁻¹ p.2

theorem Regular.const (a : smooth m) : Regular (fun _ => a) where
  base := (diffeo a).continuous.comp continuous_snd
  base_inv := (diffeo a⁻¹).continuous.comp continuous_snd
  deriv := (tangent_smooth a).continuous.comp continuous_snd
  deriv_inv := (tangent_smooth a⁻¹).continuous.comp continuous_snd

theorem Regular.mul {a b : I → smooth m} (ha : Regular a) (hb : Regular b) :
    Regular (fun t => a t * b t) where
  base := ha.base.comp (continuous_fst.prodMk hb.base)
  base_inv := by
    simp only [mul_inv_rev]
    exact hb.base_inv.comp (continuous_fst.prodMk ha.base_inv)
  deriv := by
    simp only [tangent_mul, Function.comp_apply]
    exact ha.deriv.comp (continuous_fst.prodMk hb.deriv)
  deriv_inv := by
    simp only [mul_inv_rev, tangent_mul, Function.comp_apply]
    exact hb.deriv_inv.comp (continuous_fst.prodMk ha.deriv_inv)

theorem Regular.inv {a : I → smooth m} (ha : Regular a) : Regular (fun t => (a t)⁻¹) where
  base := ha.base_inv
  base_inv := by simpa only [inv_inv] using ha.base
  deriv := ha.deriv_inv
  deriv_inv := by simpa only [inv_inv] using ha.deriv

variable (m)

/-- Identity component in the group of marked diffeomorphisms. -/
def smoothTrivial : Subgroup (smooth m) where
  carrier := {f | ∃ a : I → smooth m, Regular a ∧ a 0 = 1 ∧ a 1 = f}
  one_mem' := ⟨_, Regular.const 1, rfl, rfl⟩
  mul_mem' := by
    rintro x y ⟨a, ha, h, rfl⟩ ⟨b, hb, k, rfl⟩
    exact ⟨_, ha.mul hb, by rw [h, k, mul_one], rfl⟩
  inv_mem' := by
    rintro x ⟨a, ha, h, rfl⟩
    exact ⟨_, ha.inv, by rw [h, inv_one], rfl⟩

instance : (smoothTrivial m).Normal where
  conj_mem := by
    rintro x ⟨a, ha, h, rfl⟩ g
    exact ⟨_, ((Regular.const g).mul ha).mul (Regular.const g⁻¹),
      by rw [h, mul_one, mul_inv_cancel], rfl⟩

/-- The pure mapping class group in the smooth category, with the discrete topology. -/
def SmoothPure := smooth m ⧸ smoothTrivial m

instance : Group (SmoothPure m) := inferInstanceAs (Group (smooth m ⧸ smoothTrivial m))
instance : TopologicalSpace (SmoothPure m) := ⊥
instance : DiscreteTopology (SmoothPure m) := ⟨rfl⟩

/-- Isotopy class of a marked diffeomorphism. -/
def toSmoothPure : smooth m →* SmoothPure m := QuotientGroup.mk' (smoothTrivial m)

theorem toSmoothPure_surjective : Function.Surjective (toSmoothPure m) :=
  QuotientGroup.mk'_surjective _

theorem toSmoothPure_eq_iff (a b : smooth m) :
    toSmoothPure m a = toSmoothPure m b ↔
      ∃ w : I → smooth m, Regular w ∧ w 0 = a ∧ w 1 = b := by
  change QuotientGroup.mk a = (QuotientGroup.mk b : smooth m ⧸ smoothTrivial m) ↔ _
  rw [QuotientGroup.eq]
  constructor
  · rintro ⟨w, hw, h, k⟩
    exact ⟨_, (Regular.const a).mul hw, by rw [h, mul_one], by rw [k, mul_inv_cancel_left]⟩
  · rintro ⟨w, hw, h, k⟩
    exact ⟨_, (Regular.const a⁻¹).mul hw, by rw [h, inv_mul_cancel], by rw [k]⟩

/-- Pass to the underlying topological mapping class. -/
def toTopological : SmoothPure m →* Pure m :=
  QuotientGroup.lift (smoothTrivial m) ((toPure m).comp (smooth m).subtype) (by
    rintro x ⟨w, hw, h, rfl⟩
    change toPure m (w 1).val = 1
    rw [← map_one (toPure m), eq_comm, toPure_eq_iff]
    exact ⟨⟨fun t => (w t).val, by rw [h]; rfl, rfl, hw.base, hw.base_inv⟩⟩)

theorem toTopological_apply (a : smooth m) :
    toTopological m (toSmoothPure m a) = toPure m a.val := rfl

end Nyll.ModuliOfCurves.MappingClass
