/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.FiniteMonodromy
import Nyll.EtaleCohomology.Duality.OpenFiniteness

/-!
# Invariant cycles on a smooth proper family over an affine curve

No hypothesis is placed on the reduction maps in cohomology. Finiteness
of the cohomology of the smooth total space is used to pass from the
individual finite lifts of a class to a compatible sequence of lifts.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory
open Stacks.EtaleCohomology EtaleCohomology.Classical EtaleCohomology.Families
open EtaleCohomology.Duality

namespace EtaleCohomology.Lefschetz

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : k)) {X T : Scheme.{u}}

omit [IsAlgClosed k] [Fact ℓ.Prime] in
include hℓ in
/-- Invertibility of the prime on a scheme over the coefficient field. -/
theorem isUnit_global_prime (p : X ⟶ Spec (.of k)) : IsUnit (ℓ : Γ(X, ⊤)) := by
  let a : k →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom
  simpa only [map_natCast] using hℓ.map a

variable (B : BigEtaleSite.{u}) (Y : B.Scheme) [ConnectedSpace Y.obj]
    (hΩ : B.Contains (Spec (.of k))) (b : Spec (.of k) ⟶ Y.obj)
    (y : GeometricPoint (Spec (.of k))) (p : Y.obj ⟶ Spec (.of k))
    (g : X ⟶ Y.obj) [IsProper g] [Smooth g] (h : T ⟶ Spec (.of k)) (e : T ⟶ X)
    (sq : IsPullback e h g b) (i : ℕ)

/-- The rational action at the given geometric fibre. -/
def familyMonodromy :
    Representation ℚ_[ℓ] (EtaleFundamentalGroup Y.obj (y.map b))
      (rationalEllAdicCohomology ℓ T i) :=
  rationalMonodromy B Y hΩ b y g h e sq (isUnit_global_prime hℓ (g ≫ p)) i

/-- The invariant cycles on a fibre are restrictions of classes on the
smooth total space, with rational coefficients. -/
theorem range_fibre_eq_invariants [IsAffine Y.obj] [Smooth p]
    (hd : topologicalKrullDim Y.obj ≤ (1 : ℕ))
    [ConnectedSpace T] [IsProper h] (m : ℕ) [SmoothOfRelativeDimension m h] :
    LinearMap.range (rationalEllAdicCohomologyPullback ℓ e i) =
      (familyMonodromy hℓ B Y hΩ b y p g h e sq i).invariants := by
  let a := isUnit_global_prime hℓ (g ≫ p)
  have : ∀ r, Finite (finiteLevelCohomology X ℓ r i) :=
    fun r => finite_finiteLevelCohomology_of_smooth hℓ (g ≫ p) r i
  have := finite_ellAdicCohomology_of_smooth_proper hℓ h m i
  exact range_rationalEllAdicCohomologyPullback_eq_invariants
    (finiteMonodromy B Y hΩ b y g h e sq a i)
    (finiteMonodromy_reduction B Y hΩ b y g h e sq a i) e
    (range_finiteLevel_fibre_eq_invariants B Y hΩ b y g h e sq a i p hd)

end EtaleCohomology.Lefschetz
