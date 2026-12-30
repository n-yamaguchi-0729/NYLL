/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.PullbackCarrier
import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.BaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimensionLocal

/-!
# Relative dimension on the spread of a smooth scheme

A smooth morphism is open. If the original base maps dominantly into
the new base, every nonempty relative dimension stratum still meets the
original scheme. Hence the dimension need not be recovered by a further
shrinking.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

variable {X S Y T : Scheme.{u}} {a : X ⟶ Y} {f : X ⟶ S} {g : Y ⟶ T} {b : S ⟶ T}

/-- A cartesian projection to the model is dominant over a dominant
base map when the model is smooth. -/
theorem isDominant_of_smooth_model [Smooth g] [IsDominant b] (h : IsPullback a f g b) :
    IsDominant a := by
  have : IsDominant (pullback.snd b g) := isDominant_pullback_snd_of_isOpenMap b g g.isOpenMap
  rw [← h.flip.isoPullback_hom_snd]
  infer_instance

/-- The given dimension on a dense base change determines the relative
dimension of the entire smooth model. -/
theorem smoothOfRelativeDimension_of_dominant_baseChange
    [Smooth g] [IsDominant b] (h : IsPullback a f g b) (d : ℕ)
    [SmoothOfRelativeDimension d f] : SmoothOfRelativeDimension d g := by
  have : IsDominant a := isDominant_of_smooth_model h
  refine Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq g d fun y => ?_
  let n := relativeDimensionFunction g (isCohenMacaulay_fiber_of_smooth g) y
  let U := relativeDimensionOpen g (isCohenMacaulay_fiber_of_smooth g) n
  have hy : y ∈ U := (mem_relativeDimensionOpen g _ _ y).mpr rfl
  have hu : SmoothOfRelativeDimension n (U.ι ≫ g) :=
    smoothOfRelativeDimension_relativeDimensionOpen g n
  obtain ⟨x, hx⟩ := (IsDominant.denseRange (f := a)).exists_mem_open U.isOpen ⟨y, hy⟩
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := U.ι) (g := a)
    ⟨a x, hx⟩ x rfl
  let q := pullback.snd U.ι a ≫ f
  have hn : SmoothOfRelativeDimension n q :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension n)
      ((IsPullback.of_hasPullback U.ι a).paste_vert h) hu
  have hd : SmoothOfRelativeDimension d q := by
    have h₀ : SmoothOfRelativeDimension (0 + d) (pullback.snd U.ι a ≫ f) := inferInstance
    rwa [Nat.zero_add] at h₀
  have e : n = d := SmoothOfRelativeDimension.eq_of_smoothOfRelativeDimension q z
  exact (relativeDimensionFunction_apply g (isCohenMacaulay_fiber_of_smooth g) y).trans
    (congrArg (fun k : ℕ => (k : WithBot ℕ∞)) e)

/-- The spectrum of a coefficient field maps dominantly to that of
each of its integer subalgebras. -/
theorem isDominant_specMap_subalgebra {R : Type*} [CommRing R] {K : Type u} [Field K]
    [Algebra R K] (T : Subalgebra R K) :
    IsDominant (Spec.map (CommRingCat.ofHom (algebraMap T K))) := by
  rw [isDominant_iff]
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (algebraMap T K)).mpr
  rw [(RingHom.injective_iff_ker_eq_bot _).mp
    (show Function.Injective (algebraMap T K) from Subtype.val_injective)]
  exact bot_le

end AlgebraicGeometry
