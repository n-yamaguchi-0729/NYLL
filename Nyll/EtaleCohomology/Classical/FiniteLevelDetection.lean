/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.AdicFiniteness
public import Nyll.EtaleCohomology.Classical.LocalizedTorsion
import Nyll.EtaleCohomology.Classical.AdicProjection
import Nyll.EtaleCohomology.Classical.ConstantConnecting
import Nyll.EtaleCohomology.Classical.SequentialExact

/-!
# Detection of a rational class by finite-level pairings

An element in the kernel of reduction by one level is killed by ℓ.
If a compatible system of pairings with a fixed element vanishes on
all compatible test classes, compactness gives a bound on the order
of every value at some higher level. Nondegeneracy there bounds the
order of the fixed element. This works even when the transition maps
on test classes fail to be surjective.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct nonZeroDivisors

namespace EtaleCohomology.Classical

attribute [local instance] constantSheaf_preservesFiniteLimits

variable (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime]

/-- The kernel of one cohomological reduction is annihilated by ℓ. -/
theorem nsmul_eq_zero_of_finiteLevelReduction_eq_zero {c r : ℕ}
    (x : finiteLevelCohomology X ℓ (r + 1) c) (hx : finiteLevelReduction X ℓ r c x = 0) :
    ℓ • x = 0 := by
  obtain ⟨j, w, hs⟩ := ellPowerReduction_shortExact.{u} (Fact.out : ℓ.Prime).pos r
  let F := constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}
  obtain ⟨z, hz⟩ := Sheaf.H.longSequence_exact₂ (hs.map_of_exact F) x hx
  let g : finiteLevelCohomology X ℓ 0 c →+ finiteLevelCohomology X ℓ (r + 1) c :=
    Sheaf.H.map (F.map j) c
  let y : finiteLevelCohomology X ℓ 0 c := z
  have h : ℓ • y = 0 := by simpa using finiteLevelCohomology_nsmul_eq_zero X ℓ c 0 y
  change g y = x at hz
  exact (congrArg (ℓ • ·) hz.symm).trans
    ((map_nsmul g ℓ y).symm.trans ((congrArg g h).trans (map_zero g)))

omit [Fact ℓ.Prime] in
private theorem detect_pairing {A B C : ℕ → Type u} [∀ r, AddCommGroup (A r)]
    [∀ r, AddCommGroup (B r)] [∀ r, AddCommGroup (C r)] [∀ r, Finite (B r)]
    (p : ∀ r, A (r + 1) →+ A r) (q : ∀ r, B (r + 1) →+ B r)
    (t : ∀ r, C (r + 1) →+ C r) (hker : ∀ r z, t r z = 0 → ℓ • z = 0)
    (P : ∀ r, A r →+ B r →+ C r)
    (hp : ∀ r x y, t r (P (r + 1) x y) = P r (p r x) (q r y))
    (hd : ∀ r x, (∀ y, P r x y = 0) → x = 0)
    (x : sequentialLimit A p)
    (hx : ∀ y : sequentialLimit B q, ∀ n, P n (x.val n) (y.val n) = 0) (n : ℕ) :
    ∃ r, n ≤ r ∧ ℓ ^ (r - n) • x.val r = 0 := by
  let Q := fun r (y : B r) => ℓ ^ (r - n) • P r (x.val r) y = 0
  have hs (r : ℕ) (hr : n ≤ r) (y : B (r + 1))
      (hy : Q r (q r y)) : Q (r + 1) y := by
    dsimp only [Q] at hy ⊢
    rw [show r + 1 - n = r - n + 1 by omega, pow_succ', mul_smul]
    apply hker r
    rw [map_nsmul, hp, x.property r]
    exact hy
  obtain ⟨r, hr, h⟩ := exists_level_of_forall_sections (p := q) n Q hs (fun y => by
    dsimp only [Q]
    rw [hx y n, smul_zero])
  refine ⟨r, hr, hd r _ fun y => ?_⟩
  rw [map_nsmul, AddMonoidHom.nsmul_apply]
  exact h y

/-- A compatible family annihilating all compatible test families is zero
after rationalization, provided the finite-level pairings separate points. -/
theorem tmul_eq_zero_of_finiteLevel_pairing {a b c : ℕ}
    (ha : Finite (finiteLevelCohomology X ℓ 0 a))
    (hb : Finite (finiteLevelCohomology X ℓ 0 b))
    (P : ∀ r, finiteLevelCohomology X ℓ r a →+ finiteLevelCohomology X ℓ r b →+
      finiteLevelCohomology X ℓ r c)
    (hp : ∀ r x y, finiteLevelReduction X ℓ r c (P (r + 1) x y) =
      P r (finiteLevelReduction X ℓ r a x) (finiteLevelReduction X ℓ r b y))
    (hd : ∀ r x, (∀ y, P r x y = 0) → x = 0)
    (x : ellAdicCohomology X ℓ a)
    (hx : ∀ y : ellAdicCohomology X ℓ b, ∀ n, P n (x.val n) (y.val n) = 0) :
    (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] x = 0 := by
  have : Module.Finite ℤ_[ℓ] (ellAdicCohomology X ℓ a) :=
    finite_ellAdicCohomology_of_mod X ℓ a ha
  have : ∀ r, Finite (finiteLevelCohomology X ℓ r b) :=
    finite_finiteLevelCohomology_of_mod X ℓ b hb
  let p : ℤ_[ℓ]⁰ := ⟨ℓ, mem_nonZeroDivisors_of_ne_zero
    (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)⟩
  refine tmul_eq_zero_of_projected_smul ℚ_[ℓ] (ellAdicProjectionLinear X ℓ a) p ?_ ?_ x ?_
  · intro r z
    change ellAdicProjection X ℓ a r z = 0 ↔ ∃ y, (ℓ : ℤ_[ℓ]) ^ (r + 1) • y = z
    simp only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    exact ellAdicProjection_eq_zero_iff X ℓ a ha r z
  · intro z hz
    exact ellAdicCohomology_ext X ℓ a fun r => (hz r).trans (map_zero _).symm
  · intro n
    obtain ⟨r, hr, h⟩ := detect_pairing ℓ
      (A := fun r => finiteLevelCohomology X ℓ r a)
      (B := fun r => finiteLevelCohomology X ℓ r b)
      (C := fun r => finiteLevelCohomology X ℓ r c)
      (fun r => finiteLevelReduction X ℓ r a) (fun r => finiteLevelReduction X ℓ r b)
      (fun r => finiteLevelReduction X ℓ r c)
      (fun _ => nsmul_eq_zero_of_finiteLevelReduction_eq_zero X ℓ)
      P hp hd x hx n
    refine ⟨r, hr, ?_⟩
    change (ℓ : ℤ_[ℓ]) ^ (r - n) • x.val r = 0
    simp only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    exact h

end EtaleCohomology.Classical
