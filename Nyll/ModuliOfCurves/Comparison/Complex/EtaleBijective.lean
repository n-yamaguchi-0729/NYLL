/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.RationalDetection
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-!
# Recognizing an étale isomorphism on rational points
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Point

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}

/-- An étale map between locally finite type schemes over an algebraically
closed field which gives a bijection on rational points is an isomorphism. -/
theorem isIso_of_bijective (r : X ⟶ Spec (.of k)) [LocallyOfFiniteType r]
    (f : Y ⟶ X) [Etale f] (h : Function.Bijective (push f (s := r) rfl)) :
    IsIso f := by
  have hm : Mono f := by
    apply (pullback.isIso_diagonal_iff f).mp
    apply isIso_of_rational_lifts (pullback.fst f f ≫ f ≫ r)
    intro z
    let a := push (pullback.fst f f) (s := f ≫ r) rfl z
    let b := push (pullback.snd f f) (s := f ≫ r) (pullback.condition_assoc r).symm z
    have he : a.val ≫ f = b.val ≫ f := by
      change (z.val ≫ pullback.fst f f) ≫ f = (z.val ≫ pullback.snd f f) ≫ f
      rw [Category.assoc, Category.assoc, pullback.condition]
    have he' : a = b := h.1 (Point.ext he)
    refine ⟨a.val, pullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]
      rfl
    · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id]
      exact congrArg Point.val he'
  have : IsOpenImmersion f := IsOpenImmersion.of_flat_of_mono f
  refine isIso_of_rational_lifts r f fun x => ?_
  obtain ⟨y, hy⟩ := h.2 x
  exact ⟨y.val, congrArg Point.val hy⟩

end Point

end Nyll.ModuliOfCurves.Comparison
