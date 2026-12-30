/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Imperfect.AlgebraicDescent
public import Nyll.GaloisCohomology.HilbertianFields.Imperfect.RelativeClosure
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Filter

/-!
# Uchida's theorem on Hilbert sets over imperfect fields

Fix a scalar `b` outside the Frobenius image. Pulling a Hilbert set back
by the substitution `aᵢ^p + b * uᵢ^p` gives a member of the separable
Hilbert filter, even if the original polynomials were inseparable.
Over an imperfect Hilbertian field this proves nonemptiness.
-/

@[expose] public section

namespace HilbertianFields

open Filter Polynomial Imperfect

variable {K ι : Type*} [Field K]

/-- The linear combination of Frobenius powers with slope outside
the Frobenius image pulls arbitrary Hilbert sets back to members of
the separable Hilbert filter. -/
theorem eventually_mem_hilbertSet_linearValue (p : ℕ) [Fact p.Prime] [CharP K p]
    {b : K} (hb : ∀ c : K, c ^ p ≠ b)
    {s : Finset (Polynomial (MvPolynomial ι K))} {q : MvPolynomial ι K} (hq : q ≠ 0)
    (hs : ∀ f ∈ s, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial ι K))))) :
    ∀ᶠ a in hilbertFilter K (ι ⊕ ι), linearValue (a ^ p) b ∈ hilbertSet s q := by
  apply mem_iff_ultrafilter.mpr
  intro D hD
  have hx := isHilbertPoint_iff_tendsto.mpr (tendsto_id.mono_right hD)
  let t (a : ι ⊕ ι → K) := linearValue (a ^ p) b
  have he : germTuple D t = linearValue (germTuple D id ^ p) b := by
    funext i
    change Germ.coeRingHom D.toFilter
      ((fun a ↦ a (Sum.inl i)) ^ p + (fun _ ↦ b) * (fun a ↦ a (Sum.inr i)) ^ p) = _
    rw [map_add, map_mul, map_pow, map_pow]
    rfl
  refine eventually_mem_hilbertSet_of_algebraicClosure (D := D) (x := t) ?_ ?_ hq hs
  · rw [he]
    exact ((hx.frobenius p).linearValue b).independent
  · rw [he]
    exact hx.mem_adjoin_linearValue_of_isAlgebraic p hb

/-- Fried–Jarden, Proposition 13.4.3 (Uchida). If a Hilbertian field is
imperfect in positive characteristic, every Hilbert set is nonempty.
This includes inseparable irreducible polynomials and a simultaneous
nonvanishing condition in any finite number of parameters. -/
theorem IsHilbertian.hilbertSet_nonempty (hK : IsHilbertian K)
    (h : ringChar K ≠ 0 → ¬ PerfectField K)
    {σ : Type} [Finite σ] {s : Finset (Polynomial (MvPolynomial σ K))}
    {q : MvPolynomial σ K} (hq : q ≠ 0)
    (hs : ∀ f ∈ s, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial σ K))))) :
    (hilbertSet s q).Nonempty := by
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hp
  · have : Fact (ringChar K).Prime := ⟨hp⟩
    have hb : ∃ b : K, ∀ c : K, c ^ ringChar K ≠ b := by
      by_contra! he
      have : PerfectRing K (ringChar K) := PerfectRing.ofSurjective K (ringChar K) he
      exact h hp.ne_zero (PerfectRing.toPerfectField K (ringChar K))
    obtain ⟨b, hb⟩ := hb
    have := isHilbertian_iff_neBot.mp hK (σ ⊕ σ)
    obtain ⟨a, ha⟩ := (eventually_mem_hilbertSet_linearValue (ringChar K) hb hq hs).exists
    exact ⟨_, ha⟩
  · have : CharP K 0 := hp ▸ ringChar.charP K
    have := CharP.charP_to_charZero K
    exact hK σ s q hq (fun f hf ↦ ⟨hs f hf, (hs f hf).separable⟩)

end HilbertianFields
