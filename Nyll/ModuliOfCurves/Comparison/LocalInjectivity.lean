/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.AffinePullback
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.Topology.SeparatedMap

/-!
# Local injectivity from the diagonal

The locus of coinciding points in the topological fibre product is
the preimage of the scheme-theoretic diagonal. For an unramified
morphism this is open.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open Filter Set
open scoped Topology

universe u

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}} {r : X ⟶ Spec (.of k)}
  {s : Y ⟶ Spec (.of k)} {t : Z ⟶ Spec (.of k)}

namespace Point

variable (r : X ⟶ Spec (.of k)) (f : Y ⟶ X)

theorem pair_condition (z : Function.Pullback (push f (s := r) rfl) (push f (s := r) rfl)) :
    z.val.1.val ≫ f = z.val.2.val ≫ f :=
  congrArg Point.val z.property

/-- A pair in the same fibre gives a point of the scheme-theoretic fibre product. -/
def pair (z : Function.Pullback (push f (s := r) rfl) (push f (s := r) rfl)) :
    Point (pullback.fst f f ≫ f ≫ r) where
  val := pullback.lift z.val.1.val z.val.2.val (pair_condition r f z)
  over := by rw [pullback.lift_fst_assoc, z.val.1.over]

theorem pair_fst (z) : (pair r f z).val ≫ pullback.fst f f = z.val.1.val :=
  pullback.lift_fst _ _ _

theorem pair_snd (z) : (pair r f z).val ≫ pullback.snd f f = z.val.2.val :=
  pullback.lift_snd _ _ _

theorem pair_liesIn_diagonal [IsOpenImmersion (pullback.diagonal f)] (z) :
    (pair r f z).LiesIn ((pullback.diagonal f).opensRange) ↔
      z.val.1 = z.val.2 := by
  constructor
  · intro h
    have hsub : Set.range (pair r f z).val ⊆ Set.range (pullback.diagonal f) := by
      rintro _ ⟨x, rfl⟩
      exact h (show x ∈ (⊤ : (Spec (.of k)).Opens) from trivial)
    apply Point.ext
    rw [← pair_fst r f z, ← pair_snd r f z, ← IsOpenImmersion.lift_fac _ _ hsub,
      Category.assoc, Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd]
  · intro h
    have e : (pair r f z).val = z.val.1.val ≫ pullback.diagonal f := by
      apply pullback.hom_ext
      · rw [pair_fst, Category.assoc, pullback.diagonal_fst, Category.comp_id]
      · rw [pair_snd, Category.assoc, pullback.diagonal_snd, Category.comp_id, h]
    intro x _
    change (pair r f z).val x ∈ (pullback.diagonal f).opensRange
    rw [e]
    exact ⟨_, rfl⟩

variable [TopologicalSpace k] [T2Space k] [IsTopologicalDivisionRing k]
  [IsAffine X] [IsAffine Y]

theorem continuous_pair : Continuous (pair r f) := by
  apply continuous_of_pullback (IsPullback.of_hasPullback f f)
  · intro a
    have e : (fun z => (pair r f z).eval ((pullback.fst f f).appTop a)) =
        (fun z => z.val.1.eval a) := by
      funext z
      have h : push (pullback.fst f f) (s := f ≫ r) rfl (pair r f z) = z.val.1 :=
        Point.ext (pair_fst r f z)
      rw [← eval_push rfl, h]
    rw [e]
    exact (continuous_eval _ a).comp (continuous_fst.comp continuous_subtypeVal)
  · intro a
    have e : (fun z => (pair r f z).eval ((pullback.snd f f).appTop a)) =
        (fun z => z.val.2.eval a) := by
      funext z
      have hs : pullback.snd f f ≫ f ≫ r = pullback.fst f f ≫ f ≫ r :=
        by rw [pullback.condition_assoc]
      have h : push (pullback.snd f f) hs (pair r f z) = z.val.2 := Point.ext (pair_snd r f z)
      rw [← eval_push hs, h]
    rw [e]
    exact (continuous_eval _ a).comp (continuous_snd.comp continuous_subtypeVal)

/-- Unramified morphisms of affine schemes induce locally injective maps. -/
theorem locallyInjective [FormallyUnramified f] [LocallyOfFiniteType f] :
    IsLocallyInjective (push f (s := r) rfl) := by
  apply isLocallyInjective_iff_isOpen_diagonal.mpr
  convert (isOpen_liesIn _ ((pullback.diagonal f).opensRange)).preimage
    (continuous_pair r f) using 1
  ext z
  exact (pair_liesIn_diagonal r f z).symm

end Point

end Nyll.ModuliOfCurves.Comparison
