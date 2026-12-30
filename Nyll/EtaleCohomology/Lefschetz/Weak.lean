/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Duality.OpenPoincare
public import Nyll.EtaleCohomology.Lefschetz.WeakComplement
public import Nyll.SchemeTheory.ProjectiveSpace.AmpleComplement
import Nyll.EtaleCohomology.Classical.AdicIsomorphism

/-!
# Weak Lefschetz for an ample section

The open-closed sequence works for any closed immersion with affine
complement. Smoothness of the section is not needed. In the case of
empty complement the closed immersion is an isomorphism, since the
smooth ambient scheme is reduced.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory EtaleCohomology.Classical
open scoped AlgebraicGeometry.Scheme.Modules

namespace EtaleCohomology.Lefschetz

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : k)) {X : Scheme.{u}} [ConnectedSpace X]
    (p : X ⟶ Spec (.of k)) [IsProper p] (m : ℕ) [SmoothOfRelativeDimension (m + 1) p]

include hℓ p

/-- Weak Lefschetz at every finite level for a closed immersion with affine
complement in a smooth connected proper scheme over an algebraically closed field. -/
theorem weakLefschetz_finiteLevel_of_affineComplement {Y : Scheme.{u}} (j : Y ⟶ X)
    [IsClosedImmersion j] (U : X.Opens) (ha : IsAffineOpen U)
    (hu : Set.range U.ι.base = (Set.range j.base)ᶜ) (r : ℕ) :
    (∀ q, q ≤ m → Function.Injective (finiteLevelCohomologyPullback ℓ j r q)) ∧
    (∀ q, q < m → Function.Surjective (finiteLevelCohomologyPullback ℓ j r q)) := by
  by_cases h : (U : Set X).Nonempty
  · exact weakLefschetz_finiteLevel_of_openComplement j U.ι hu ℓ
      (fun _ hi => Duality.subsingleton_compactSupport_of_smooth_affineOpen p
        (d := m + 1) hℓ U ha h (Nat.lt_succ_of_le hi)) r
  have : Surjective j := by
    rw [Scheme.Opens.range_ι] at hu
    refine ⟨fun x => ?_⟩
    change x ∈ Set.range j
    by_contra hx
    exact h ⟨x, show x ∈ (U : Set X) from hu.symm ▸ (show x ∈ (Set.range j)ᶜ from hx)⟩
  have : Smooth p := SmoothOfRelativeDimension.smooth (m + 1) p
  have := isNormal_of_smooth_over_field p
  have : IsIso j := isIso_of_isClosedImmersion_of_surjective j
  exact ⟨fun q _ => (finiteLevelCohomologyIso ℓ (asIso j) r q).injective,
    fun q _ => (finiteLevelCohomologyIso ℓ (asIso j) r q).surjective⟩

variable (L : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (hL : Scheme.Modules.IsAmple X L) (s : Γ(L, ⊤))

include hL

/-- For the zero scheme of a section of an ample invertible module the
finite-level restriction is injective up to the middle degree of a divisor
and surjective below that degree. -/
theorem weakLefschetz_finiteLevel (r : ℕ) :
    let j := (zeroScheme X L s).subschemeι
    (∀ q, q ≤ m → Function.Injective (finiteLevelCohomologyPullback ℓ j r q)) ∧
    (∀ q, q < m → Function.Surjective (finiteLevelCohomologyPullback ℓ j r q)) := by
  obtain ⟨U, ha, hu⟩ := exists_affineOpen_complement_zeroScheme p L hL s
  exact weakLefschetz_finiteLevel_of_affineComplement hℓ p m _ U ha hu r

/-- The integral and rational Weak Lefschetz theorem for an ample section. -/
theorem weakLefschetz :
    let j := (zeroScheme X L s).subschemeι
    (Function.Injective (ellAdicCohomologyPullback ℓ j m) ∧
      Function.Injective (rationalEllAdicCohomologyPullback ℓ j m)) ∧
    ∀ q, q < m → Function.Bijective (ellAdicCohomologyPullback ℓ j q) ∧
      Function.Bijective (rationalEllAdicCohomologyPullback ℓ j q) := by
  exact weakLefschetz_adic_of_finiteLevel ℓ (zeroScheme X L s).subschemeι
    (weakLefschetz_finiteLevel hℓ p m L hL s)

end EtaleCohomology.Lefschetz
