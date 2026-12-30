/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.Nat.Find

/-! # The first nonfixed primitive-root level determines a positive depth -/

public section

namespace JannsenWingberg.CyclotomicMarking

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Once the first level is fixed and some finite level is not, the same
subgroup has a positive last completely fixed level. All smaller primitive-root
levels are fixed, and the next level has an actual moved root. -/
theorem exists_primitiveRoot_fixed_depth (p : ℕ) (H : Subgroup (L ≃ₐ[K] L))
    (hFirst : ∀ (ζ : L), IsPrimitiveRoot ζ p → ∀ g ∈ H, g ζ = ζ)
    (hMoved : ∃ n : ℕ, ∃ ζ : L, IsPrimitiveRoot ζ (p ^ n) ∧ ∃ g ∈ H, g ζ ≠ ζ) :
    ∃ s : ℕ, 0 < s ∧
      (∀ n ≤ s, ∀ ζ : L, IsPrimitiveRoot ζ (p ^ n) → ∀ g ∈ H, g ζ = ζ) ∧
      ∃ ζ : L, IsPrimitiveRoot ζ (p ^ (s + 1)) ∧ ∃ g ∈ H, g ζ ≠ ζ := by
  classical
  let Bad (n : ℕ) : Prop := ∃ ζ : L, IsPrimitiveRoot ζ (p ^ n) ∧ ∃ g ∈ H, g ζ ≠ ζ
  have hBad : ∃ n, Bad n := hMoved
  let k := Nat.find hBad
  have hk : Bad k := Nat.find_spec hBad
  have hk0 : k ≠ 0 := by
    intro h0
    obtain ⟨ζ, hζ, g, _, hmove⟩ := hk
    rw [h0, pow_zero] at hζ
    have hζ1 : ζ = 1 := IsPrimitiveRoot.one_right_iff.mp hζ
    subst ζ
    exact hmove (map_one g)
  have hk1 : k ≠ 1 := by
    intro h1
    obtain ⟨ζ, hζ, g, hg, hmove⟩ := hk
    rw [h1, pow_one] at hζ
    exact hmove (hFirst ζ hζ g hg)
  have hk2 : 2 ≤ k := by omega
  refine ⟨k - 1, by omega, ?_, ?_⟩
  · intro n hn ζ hζ g hg
    apply Classical.byContradiction
    intro hmove
    exact Nat.find_min hBad (show n < k by omega) ⟨ζ, hζ, g, hg, hmove⟩
  · have hsucc : k - 1 + 1 = k := by omega
    simpa only [hsucc] using hk

end JannsenWingberg.CyclotomicMarking
