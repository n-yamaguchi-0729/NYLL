/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Infinitesimal.AffineVectorField
public import Nyll.ModuliOfCurves.Infinitesimal.Graph

/-!
# Vertical infinitesimal endomorphisms

A vertical endomorphism of the dual-number family reducing to the
identity displaces affine points. We keep the base change square
arbitrary so that the resulting field works for any chosen pullback.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Infinitesimal

open CategoryTheory AlgebraicGeometry

universe u

variable {K R : CommRingCat.{u}} {X Z : Scheme.{u}}
  {π : Z ⟶ X} {b : Z ⟶ Spec (dual K)} {p : X ⟶ Spec K}

/-- A vertical map acting as the identity on the special fiber. -/
structure Vertical (b : Z ⟶ Spec (dual K)) where
  /-- Endomorphism of the total space. -/
  hom : Z ⟶ Z
  /-- The map induces the identity on the base. -/
  over : hom ≫ b = b
  /-- Identity on the special fiber, tested on arbitrary schemes. -/
  reduced : ∀ {Y : Scheme.{u}} (j : Y ⟶ Z) (y : Y ⟶ Spec K),
    j ≫ b = y ≫ zeroSection K → j ≫ hom = j

namespace Vertical

/-- It suffices to check reduction on one pullback of the zero section. -/
def ofPullback {Y : Scheme.{u}} {j : Y ⟶ Z} {y : Y ⟶ Spec K}
    (hc : IsPullback j y b (zeroSection K)) (σ : Z ⟶ Z)
    (hσ : σ ≫ b = b) (hj : j ≫ σ = j) : Vertical b where
  hom := σ
  over := hσ
  reduced a f h := by
    simpa only [← Category.assoc, hc.lift_fst] using
      congrArg (hc.lift a f h ≫ ·) hj

variable (σ : Vertical b) (sq : IsPullback π b p (dualNumberToBase K))

/-- The natural infinitesimal displacement determined by a vertical map. -/
def field : AffineVectorField p where
  point q := graph sq q ≫ σ.hom ≫ π
  reduced q := by
    rw [← Category.assoc, ← Category.assoc, σ.reduced _ (q ≫ p)
      (by rw [Category.assoc, graph_reduced]), Category.assoc, graph_fst, zeroSection_toBase_assoc]
  over q := by
    rw [Category.assoc, Category.assoc, sq.w, ← Category.assoc σ.hom, σ.over,
      ← sq.w, graph_fst_assoc]
  natural f q := by
    rw [← Category.assoc, graph_natural]

theorem field_fixed (s : Spec K ⟶ X) (hs : s ≫ p = 𝟙 _)
    (τ : Spec (dual K) ⟶ Z) (hτ : τ ≫ b = 𝟙 _) (hp : τ ≫ π = dualNumberToBase K ≫ s)
    (he : τ ≫ σ.hom = τ) :
    (σ.field sq).point s = dualNumberToBase K ≫ s := by
  have e := sq.hom_ext ((graph_fst sq s).trans hp.symm) ((graph_section sq s hs).trans hτ.symm)
  change graph sq s ≫ σ.hom ≫ π = _
  rw [e, ← Category.assoc, he, hp]

/-- Evaluate the displacement on an arbitrary affine point of the family. -/
theorem specialize_field (r : Spec R ⟶ Z) :
    Spec.map (specialize (Spec.preimage (r ≫ b))) ≫ (σ.field sq).point (r ≫ π) =
      r ≫ σ.hom ≫ π := by
  change _ ≫ graph sq (r ≫ π) ≫ σ.hom ≫ π = _
  rw [← Category.assoc, graph_specialize]

end Vertical

end Nyll.ModuliOfCurves.Infinitesimal
