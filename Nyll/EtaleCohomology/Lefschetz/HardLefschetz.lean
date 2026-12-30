/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.Components
public import Nyll.EtaleCohomology.Lefschetz.Graded
import Nyll.EtaleCohomology.Lefschetz.UpperVanishing
import Nyll.EtaleCohomology.Lefschetz.FiniteFieldDescent
import Nyll.EtaleCohomology.Lefschetz.FinitePencil

/-!
# Hard Lefschetz for rational ℓ-adic cohomology

For a smooth proper scheme of pure dimension `n` over an algebraically
closed field, cup product with the `i`th power of an ample first Chern
class identifies the cohomology in degrees `n - i` and `n + i`. The
coefficient convention uses a compatible system of roots of unity
over the algebraically closed field to identify the Tate twists.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Scheme.Modules

namespace EtaleCohomology

open Lefschetz

/-- Hard Lefschetz (Deligne, Weil II, Theorem 4.1.1). The field can have
any characteristic different from ℓ. The scheme can be disconnected. -/
theorem hardLefschetz {k : Type u} [Field k] [IsAlgClosed k]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k)) {X : Scheme.{u}}
    (n : ℕ) (p : X ⟶ Spec (.of k)) [IsProper p] [SmoothOfRelativeDimension n p]
    {L : X.Modules} (hL : IsInvertible L) (ha : @IsAmple X L hL.stacksLine)
    (i : ℕ) (hi : i ≤ n) :
    let _ : Smooth p := SmoothOfRelativeDimension.smooth n p
    Function.Bijective (lefschetzMap (rationalSmoothCycleClass p hℓ hL) n i hi) := by
  have := SmoothOfRelativeDimension.smooth n p
  refine bijective_lefschetzMap_of_algebraicClosure_finite p hℓ n i hi hL ha ?_
  intro F _ _ hF Y _ q _ _ M hM hA
  exact bijective_lefschetzMap_of_finite_field_closure F hF n i hi q hM hA

/-- The same statement for every nonnegative exponent, with the source in
integer degree. For an exponent above the dimension both groups vanish. -/
theorem hardLefschetz_all {k : Type u} [Field k] [IsAlgClosed k]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k)) {X : Scheme.{u}}
    (n : ℕ) (p : X ⟶ Spec (.of k)) [IsProper p] [SmoothOfRelativeDimension n p]
    {L : X.Modules} (hL : IsInvertible L) (ha : @IsAmple X L hL.stacksLine)
    (i : ℕ) :
    let _ : Smooth p := SmoothOfRelativeDimension.smooth n p
    Function.Bijective (gradedLefschetzMap (rationalSmoothCycleClass p hℓ hL) n i) := by
  have := SmoothOfRelativeDimension.smooth n p
  by_cases hi : i ≤ n
  · exact (bijective_gradedLefschetzMap_iff _ n i hi).mpr (hardLefschetz hℓ n p hL ha i hi)
  have := subsingleton_gradedCohomology_of_neg ℓ X (d := (n : ℤ) - i) (by omega)
  have := subsingleton_rationalEllAdicCohomology_above_top hℓ p n (i := n + i) (by omega)
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

end EtaleCohomology
