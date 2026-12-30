/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.SectionSupport
public import Nyll.EtaleCohomology.Lefschetz.AmpleDivisor
public import Nyll.SchemeTheory.ProjectiveSpace.SmoothAmpleSection

/-!
# Nonvanishing of the ample class

Cut down to a smooth curve, restricting the original ample line bundle
at each step. The comparison of first Chern classes is for closed
immersions and imposes no dominance hypothesis.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Scheme.Modules

namespace EtaleCohomology.Lefschetz

variable {K : Type u} [Field K] [IsAlgClosed K] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : K)) {X : Scheme.{u}} [IsIntegral X]

/-- The rational first Chern class of an ample line bundle is nonzero in
every positive dimension on a smooth proper integral variety. -/
theorem rationalInvertibleModuleCycleClass_ne_zero_of_isAmple (n : ℕ) (hn : 0 < n)
    (p : X ⟶ Spec (.of K)) [IsProper p] [SmoothOfRelativeDimension n p]
    {L : X.Modules} (hL : IsInvertible L) (ha : @IsAmple X L hL.stacksLine) :
    rationalInvertibleModuleCycleClass p ℓ hℓ hL ≠ 0 := by
  induction n generalizing X with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact rationalInvertibleModuleCycleClass_ne_zero_of_isAmple_curve p ℓ hℓ hL ha
    obtain ⟨d, -, h⟩ := exists_smooth_integral_section_of_isAmple p m hm hL ha
    obtain ⟨M, hM, s, -, -, hi, hs⟩ := h d le_rfl
    let j := (@AlgebraicGeometry.zeroScheme X M hM s).subschemeι
    have hne := ih hm (j ≫ p) (hL.pullback j) (hL.isAmple_pullback_of_isClosedImmersion ha j)
    intro he
    apply hne
    rw [← rationalInvertibleModuleCycleClass_pullback j hL p ℓ hℓ, he, map_zero]

/-- Replacing an ample bundle by an isomorphic positive power preserves
the Lefschetz isomorphism in every degree. -/
theorem bijective_lefschetzMap_of_iso_tensorPow_iff (p : X ⟶ Spec (.of K))
    {L M : X.Modules} (hL : IsInvertible L) (hM : IsInvertible M)
    {d : ℕ} (hd : 0 < d) (e : L.tensorPow d ≅ M) (n i : ℕ) (hi : i ≤ n) :
    Function.Bijective (lefschetzMap (rationalInvertibleModuleCycleClass p ℓ hℓ hM) n i hi) ↔
      Function.Bijective (lefschetzMap (rationalInvertibleModuleCycleClass p ℓ hℓ hL) n i hi) := by
  rw [← rationalInvertibleModuleCycleClass_iso p ℓ hℓ (hL.tensorPow d) hM e,
    rationalInvertibleModuleCycleClass_tensorPow]
  exact bijective_lefschetzMap_nsmul_iff _ n i hi d hd

end EtaleCohomology.Lefschetz
