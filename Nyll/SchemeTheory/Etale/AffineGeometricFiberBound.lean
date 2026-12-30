/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Etale.EtaleFieldPointGlobalBound
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.SetTheory.Cardinal.Finite
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.EtaleDiagonalComplement


/-!
# Uniform bounds for étale geometric fibers

Stacks Tags 03JA and 03WU bound the points of every field-valued pullback
of an étale morphism with quasi-compact source. The affine case applies
the same bound to maps between spectra.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Etale

/-- A quasi-compact source supplies one finite bound on every geometric
fiber of an étale morphism, independently of the separably closed field and
its actual map to the arbitrary target. -/
theorem exists_uniform_geometricFiber_bound
    {U X : Scheme.{u}} [CompactSpace U] (f : U ⟶ X) [Etale f] :
    ∃ N : ℕ, ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω]
      (s : Spec (CommRingCat.of Ω) ⟶ X),
      Finite (pullback f s : Scheme.{u}) ∧ Nat.card (pullback f s : Scheme.{u}) ≤ N := by
  obtain ⟨N, hN⟩ := AlgebraicGeometry.exists_nat_boundsFiberDegrees_of_etale_of_compactSpace f
  refine ⟨N, ?_⟩
  intro Ω _ _ s
  have bounds := ((AlgebraicGeometry.etale_boundsFiberDegrees_tfae f N).out 1 2).mp hN
  have hcard : Cardinal.mk (pullback f s : Scheme.{u}) ≤ N :=
    (Cardinal.mk_congr (pullbackSymmetry f s).hom.homeomorph.toEquiv).trans_le
      (bounds Ω s)
  refine ⟨Cardinal.mk_lt_aleph0_iff.mp (hcard.trans_lt Cardinal.natCast_lt_aleph0), ?_⟩
  simpa only [Cardinal.toNat_mk, Cardinal.toNat_natCast] using
    Cardinal.toNat_le_toNat hcard Cardinal.natCast_lt_aleph0

/-- All geometric fibers of an étale morphism between affine spectra have
one finite bound, independent of the separably closed field and its actual
map to the base. Finiteness is asserted as well as the `Nat.card` inequality. -/
theorem exists_uniform_geometricFiber_bound_spec
    {R S : CommRingCat.{u}} (f : Spec S ⟶ Spec R) [Etale f] :
    ∃ N : ℕ, ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω]
      (s : Spec (CommRingCat.of Ω) ⟶ Spec R),
      Finite (pullback f s : Scheme.{u}) ∧
        Nat.card (pullback f s : Scheme.{u}) ≤ N :=
  exists_uniform_geometricFiber_bound f

end AlgebraicGeometry.Etale
