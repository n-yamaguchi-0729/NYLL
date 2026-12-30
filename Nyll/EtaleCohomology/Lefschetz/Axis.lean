/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.PencilRestriction
public import Nyll.EtaleCohomology.Lefschetz.SmoothDivisor
import Nyll.EtaleCohomology.Duality.RationalSupport
import Nyll.EtaleCohomology.Lefschetz.GysinKernel
import Mathlib.AlgebraicGeometry.Limits
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Zero

/-!
# Classes supported on the axis of a pencil

The adjoint of restriction is exact in the required range. Orthogonality
of complementary supports puts the kernel of open restriction in the
Gysin image. In the reverse direction weak Lefschetz lifts the class
from the divisor and the divisor class vanishes on the open.

For a curve fibre the axis need not be connected. Its degree-one
cohomology vanishes by Artin vanishing in dimension zero.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory EtaleCohomology.Classical EtaleCohomology.Duality

namespace EtaleCohomology.Lefschetz

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : k)) {Y D : Scheme.{u}} [ConnectedSpace Y]
    (p : Y ⟶ Spec (.of k)) [IsProper p]

include hℓ p

/-- Removing a zero-dimensional closed subscheme of a smooth proper
connected curve induces an injection on first cohomology. -/
theorem injective_pullback_of_curve_complement [SmoothOfRelativeDimension 1 p]
    (d : D ⟶ Y) [IsClosedImmersion d] (hd : Nonempty D → topologicalKrullDim D = 0)
    {V : Scheme.{u}} (v : V ⟶ Y) [IsOpenImmersion v]
    (hv : Set.range v.base = (Set.range d.base)ᶜ) :
    Function.Injective (rationalEllAdicCohomologyPullback ℓ v 1) := by
  have : IsAffine D := by
    rcases isEmpty_or_nonempty D with he | he
    · infer_instance
    exact isAffine_of_finiteType_of_dimension_zero k (d ≫ p) (hd he)
  have hdim : topologicalKrullDim D ≤ 0 := by
    rcases isEmpty_or_nonempty D with he | he
    · rw [(topologicalKrullDim_eq_bot_iff_isEmpty D).mpr he]
      exact bot_le
    exact (hd he).le
  have hz : Subsingleton (rationalEllAdicCohomology ℓ D 1) :=
    subsingleton_rationalEllAdicCohomology_of_isAffine (d ≫ p) (d := 0)
      (by simpa using hdim) (by decide) ℓ
  obtain ⟨t, -, hp⟩ := exists_perfect_rational_trace hℓ p 1
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  apply (hp 1 1 rfl).nondegenerate.2 y
  intro x
  change t (rationalEllAdicCup Y ℓ 1 1 (2 * 1) rfl x y) = 0
  rw [rationalEllAdicCup_eq_zero_of_openComplement d v hv ℓ rfl x y
    (hz.elim _ _) hy, map_zero]

/-- The Gysin map is exact with open restriction when the source
degree on the divisor is below its middle degree. -/
theorem exists_exact_gysin_of_smooth_divisor (m : ℕ) [SmoothOfRelativeDimension (m + 1) p]
    [ConnectedSpace D] (d : D ⟶ Y) [IsClosedImmersion d] [SmoothOfRelativeDimension m (d ≫ p)]
    (η : rationalEllAdicCohomology ℓ Y 2) (V : Y.Opens) (ha : IsAffineOpen V)
    (hv : Set.range V.ι.base = (Set.range d.base)ᶜ) (hη : η ≠ 0)
    (hs : rationalEllAdicCohomologyPullback ℓ V.ι 2 η = 0)
    (b : ℕ) (hb : b < m) :
    ∃ g : rationalEllAdicCohomology ℓ D b →ₗ[ℚ_[ℓ]] rationalEllAdicCohomology ℓ Y (b + 2),
      Function.Exact g (rationalEllAdicCohomologyPullback ℓ V.ι (b + 2)) ∧
      ∀ x, g (rationalEllAdicCohomologyPullback ℓ d b x) =
        rationalEllAdicCup Y ℓ b 2 (b + 2) rfl x η := by
  let a := 2 * m - b
  have hab : a + b = 2 * m := by dsimp [a]; omega
  have htop : a + (b + 2) = 2 * (m + 1) := by omega
  obtain ⟨t, u, ht, hu, he⟩ := exists_traces_of_smooth_divisor hℓ p m d η V hv hη hs
  let P := (tracePairing Y ℓ t htop).flip
  let Q := (tracePairing D ℓ u hab).flip
  have : P.IsPerfPair := (isPerfPair_tracePairing_of_smooth_proper hℓ p (m + 1) t ht htop).flip
  have : Q.IsPerfPair := (isPerfPair_tracePairing_of_smooth_proper hℓ (d ≫ p) m u hu hab).flip
  obtain ⟨g, hadj, hclass⟩ := exists_gysin_of_trace d η a b P Q (he a b hab)
  refine ⟨g, exact_gysin_of_disjoint_support (rationalEllAdicCohomologyPullback ℓ d a)
    g _ P Q hadj ?_ ?_, hclass⟩
  · intro y x hy hx
    change t (rationalEllAdicCup Y ℓ a (b + 2) (2 * (m + 1)) htop x y) = 0
    rw [rationalEllAdicCup_eq_zero_of_openComplement d V.ι hv ℓ htop x y hx hy, map_zero]
  · intro z
    have hw (r : ℕ) : Function.Bijective (finiteLevelCohomologyPullback ℓ d r b) := by
      have h := weakLefschetz_finiteLevel_of_affineComplement hℓ p m d V ha hv r
      exact ⟨h.1 _ hb.le, h.2 _ hb⟩
    obtain ⟨x, rfl⟩ := (bijective_rationalEllAdicCohomologyPullback_of_finiteLevel ℓ d b hw).2 z
    rw [hclass, rationalEllAdicCohomologyPullback_cup, hs, map_zero]

omit p in
/-- On a pencil fibre of dimension at least two the classes supported
on the axis are already restrictions of ambient classes. Here the axis
is cut out by the restriction of the second section of the same bundle. -/
theorem ker_pullback_le_range_of_smooth_axis
    {X : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace D]
    (q : X ⟶ Spec (.of k)) [IsProper q] (a : ℕ) [SmoothOfRelativeDimension (a + 2 + 1) q]
    (j : Y ⟶ X) [IsClosedImmersion j] [SmoothOfRelativeDimension (a + 2) (j ≫ q)]
    (U : X.Opens) (ha : IsAffineOpen U) (hu : Set.range U.ι.base = (Set.range j.base)ᶜ)
    (d : D ⟶ Y) [IsClosedImmersion d] [SmoothOfRelativeDimension (a + 1) (d ≫ j ≫ q)]
    (η : rationalEllAdicCohomology ℓ X 2) (V : Y.Opens) (hb : IsAffineOpen V)
    (hv : Set.range V.ι.base = (Set.range d.base)ᶜ)
    (hη : rationalEllAdicCohomologyPullback ℓ j 2 η ≠ 0)
    (hs : rationalEllAdicCohomologyPullback ℓ V.ι 2
      (rationalEllAdicCohomologyPullback ℓ j 2 η) = 0) :
    LinearMap.ker (rationalEllAdicCohomologyPullback ℓ V.ι (a + 2)) ≤
      LinearMap.range (rationalEllAdicCohomologyPullback ℓ j (a + 2)) := by
  obtain ⟨g, hex, hc⟩ := exists_exact_gysin_of_smooth_divisor hℓ (j ≫ q) (a + 1)
    d _ V hb hv hη hs a (Nat.lt_succ_self a)
  refine ker_pullback_le_range_of_axis j d V.ι η a g hex ?_ ?_ hc
  · intro n
    have hw := weakLefschetz_finiteLevel_of_affineComplement hℓ q (a + 2) j U ha hu n
    exact ⟨hw.1 _ (by omega), hw.2 _ (by omega)⟩
  · intro n
    have hw := weakLefschetz_finiteLevel_of_affineComplement hℓ (j ≫ q) (a + 1) d V hb hv n
    exact ⟨hw.1 _ (by omega), hw.2 _ (by omega)⟩

end EtaleCohomology.Lefschetz
