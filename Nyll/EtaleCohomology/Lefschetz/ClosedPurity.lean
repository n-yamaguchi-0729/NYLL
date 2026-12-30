/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.FibrePurity
public import Nyll.EtaleCohomology.Families.ClosedFrobenius
public import Nyll.EtaleCohomology.Lefschetz.FamilyInvariants
import Nyll.EtaleCohomology.Duality.ClosedFiniteness

/-!
# Pointwise purity of the arithmetic monodromy

Use proper base change at a closed point and the comparison with the
geometric Frobenius of the residue field. This proves purity for the
arithmetic action on the cohomology of the marked geometric fibre.
-/

public section

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory CategoryTheory.Limits
open Stacks.EtaleCohomology Stacks.Frobenius
open EtaleCohomology.Classical EtaleCohomology.Families EtaleCohomology.Duality

namespace EtaleCohomology.Lefschetz

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsAlgClosed Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hk : IsUnit (ℓ : k))
    (B : BigEtaleSite.{u}) (Y : B.Scheme) [ConnectedSpace Y.obj]
    (f : Y.obj ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    {X T : Scheme.{u}} (g : X ⟶ Y.obj) [IsProper g] [Smooth g]
    (hΩ : B.Contains (Spec (.of Ω))) (b : Spec (.of Ω) ⟶ Y.obj)
    (y : GeometricPoint (Spec (.of Ω))) (h : T ⟶ Spec (.of Ω)) [IsProper h]
    (e : T ⟶ X) (sq : IsPullback e h g b) (i : ℕ)

/-- For each closed point the roots of the characteristic polynomial of
its Frobenius action have the same positive complex absolute value. -/
theorem constant_norm_closed_frobenius
    (ι : ℚ_[ℓ] →+* ℂ) (c : closedPoints Y.obj)
    (hc : B.Contains (Spec (.of (Y.obj.residueField c.val)))) :
    letI := finiteDimensional_rationalEllAdicCohomology_of_proper ℓ h i
    let ρ := rationalMonodromy B Y hΩ b y g h e sq (isUnit_global_prime hk (g ≫ f)) i
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ,
      ((ρ (geometricFrobeniusFamily f (y.map b) c)).charpoly.map ι).IsRoot z → ‖z‖ = r := by
  let κ := Y.obj.residueField c.val
  have : Finite κ := finite_residueField f c.val c.property
  have := Fintype.ofFinite κ
  let p := ringChar κ
  obtain ⟨q, hq, hcard⟩ := FiniteField.card κ p
  have : Fact p.Prime := ⟨hq⟩
  have hl : IsUnit (ℓ : κ) := by
    simpa only [map_natCast] using hk.map (fieldToResidue f c.val).hom
  have hne : ℓ ≠ p := fun he =>
    hl.ne_zero (by rw [he]; exact (ringChar.spec κ _).2 (dvd_refl _))
  let v := Y.obj.fromSpecResidueField c.val
  let d := pullback.snd g v
  have := finiteDimensional_rationalEllAdicCohomology_of_proper ℓ h i
  let ρ := rationalMonodromy B Y hΩ b y g h e sq (isUnit_global_prime hk (g ≫ f)) i
  obtain ⟨L, hL⟩ := closedFrobenius_transport B Y f g hΩ b y h e sq
    (isUnit_global_prime hk (g ≫ f)) i c hc d (pullback.fst g v)
    (IsPullback.of_hasPullback g v) (isUnit_global_prime hl d) p q hcard
  have hw := pure_of_frobenius_transport (k := κ) (K := AlgebraicClosure κ) d p q hcard hne i
    (ρ (geometricFrobeniusFamily f (y.map b) c)) L hL ι
  have hpos : 0 < p ^ (q : ℕ) := pow_pos hq.pos (q : ℕ)
  exact ⟨((p ^ (q : ℕ) : ℕ) : ℝ) ^ (((i : ℤ) : ℝ) / 2),
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hpos) _, fun z hz => (hw z hz).norm_eq⟩

end EtaleCohomology.Lefschetz
