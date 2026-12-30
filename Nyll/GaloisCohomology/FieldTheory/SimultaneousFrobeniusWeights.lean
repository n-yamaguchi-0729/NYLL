/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.FieldTheory.FrobeniusWeights

/-! # Comparing all Frobenius orbits of a finite family at once -/

public section

universe u

open Finset

namespace GaloisCohomology

universe v

variable {Ω : Type u} {Ω' ι τ M : Type*} [Field Ω] [Field Ω'] [Fintype ι] [Finite τ]
    [AddCommGroup M] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) Ω'] [Infinite Ω']
    [Algebra.IsAlgebraic (ZMod p) Ω']

open scoped Classical in
/-- A finite list of orbit representatives can use the same shifts
in all the identities comparing two monomials. The vectors and the
first shift are independent of the second monomial. -/
theorem exists_simultaneous_frobenius_weights (e : τ → Ω ≃+* Ω')
    (g : ι → Ω ≃+* Ω') (v : ι → M) :
    ∃ (J : ℕ) (B : τ → M), ∀ {κ : Type v} [Fintype κ] (h : κ → Ω ≃+* Ω'),
      ∃ (N : ℕ) (A : τ → κ → ℕ), ∀ s,
        (∀ l, SameFrobeniusOrbit p (h l) (e s) →
          ∀ x, h l x ^ p ^ (J + N) = e s x ^ p ^ A s l) ∧
        ∀ (f : M →ₗ[ℤ] ℤ) (t : κ → ℤ),
          (∀ ζ : Ωˣ, (∏ i, Units.map (g i).toRingHom.toMonoidHom ζ ^ f (v i)) =
            ∏ l, Units.map (h l).toRingHom.toMonoidHom ζ ^ t l) →
          f (B s) * (p : ℤ) ^ N =
            ∑ l ∈ Finset.univ.filter (fun l ↦ SameFrobeniusOrbit p (h l) (e s)),
              (p : ℤ) ^ A s l * t l := by
  let := Fintype.ofFinite τ
  choose j b H using fun s ↦ exists_frobenius_weights p (e s) g v
  let J := Finset.univ.sup j
  let B (s : τ) := (p : ℤ) ^ (J - j s) • b s
  refine ⟨J, B, ?_⟩
  intro κ _ h
  choose m a ha hw using fun s ↦ H s h
  let N := Finset.univ.sup m
  let d (s : τ) := J - j s + (N - m s)
  refine ⟨N, fun s l ↦ a s l + d s, fun s ↦ ?_⟩
  have hj : j s ≤ J := Finset.le_sup (f := j) (Finset.mem_univ s)
  have hm : m s ≤ N := Finset.le_sup (f := m) (Finset.mem_univ s)
  constructor
  · intro l hl x
    have hs : J + N = j s + m s + d s := by unfold d; omega
    rw [hs, pow_add, pow_mul, ha s l hl x, ← pow_mul, ← pow_add]
  intro f t ht
  have hs : f (B s) * (p : ℤ) ^ N = f (b s) * (p : ℤ) ^ m s * (p : ℤ) ^ d s := by
    dsimp only [B]
    rw [map_smul, smul_eq_mul, mul_comm _ (f (b s)), mul_assoc, ← pow_add,
      mul_assoc, ← pow_add, show J - j s + N = m s + d s by unfold d; omega]
  rw [hs, hw s f t ht, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_right_comm, ← pow_add]

end GaloisCohomology
