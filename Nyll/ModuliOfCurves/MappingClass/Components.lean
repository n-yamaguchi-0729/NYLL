/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.MappingClass.MetricAction
public import Nyll.ModuliOfCurves.MappingClass.SmoothIsotopy

/-!
# Path components of the group acting on metrics

The projection to marked diffeomorphisms induces the pure mapping class
group on components. The proof lifts an isotopy to the semidirect product
with prescribed endpoints, and verifies continuity of the orbit of every
metric, including when the family moves points of the surface.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.MappingClass

open scoped Manifold ContDiff unitInterval

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold model ∞ X]
  {ι : Type v} (m : ι ↪ X)

/-- Continuous variation of representatives and markings. -/
def variations : Set (I → Changes m) := {w |
  Regular (fun t => (w t).right) ∧ Continuous (fun p : I × X => scale (w p.1).left p.2)}

/-- Discard the scale factor and take the isotopy class. -/
def component : Changes m →* SmoothPure m :=
  (toSmoothPure m).comp SemidirectProduct.rightHom

theorem component_surjective : Function.Surjective (component m) :=
  (toSmoothPure_surjective m).comp SemidirectProduct.rightHom_surjective

theorem same_component (w : I → Changes m) (hw : w ∈ variations m) :
    component m (w 0) = component m (w 1) :=
  (toSmoothPure_eq_iff m _ _).mpr ⟨_, hw.1, rfl, rfl⟩

theorem exists_variation (a b : Changes m) (h : component m a = component m b) :
    ∃ w ∈ variations m, w 0 = a ∧ w 1 = b := by
  obtain ⟨d, hd, h0, h1⟩ := (toSmoothPure_eq_iff m a.right b.right).mp h
  obtain ⟨f, hf, hg, hc⟩ := scale_path a.left b.left
  exact ⟨fun t => ⟨f t, d t⟩, ⟨hd, hc⟩, SemidirectProduct.ext hf h0, SemidirectProduct.ext hg h1⟩

theorem continuous_variation (w : I → Changes m) (hw : w ∈ variations m) (q : Metrics X) :
    Continuous fun t => w t • q := by
  have h : Continuous (fun t => (changeMetric (w t) q).val) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hc : Continuous (fun p : I × TangentBundle model X => (p.1, p.2.proj)) :=
      continuous_fst.prodMk (smooth_projection.continuous.comp continuous_snd)
    exact (hw.2.comp hc).mul (q.val.continuous.comp hw.1.deriv_inv)
  exact continuous_induced_rng.mpr h

end Nyll.ModuliOfCurves.MappingClass
