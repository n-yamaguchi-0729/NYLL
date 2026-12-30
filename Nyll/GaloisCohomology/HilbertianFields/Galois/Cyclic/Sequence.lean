/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Cyclic.Generators
public import Nyll.GaloisCohomology.HilbertianFields.Galois.Disjoint.Realization

/-!
# Linearly disjoint sequences of cyclic extensions

Use stability of the generic Kummer and Artin–Schreier equations to
obtain cyclic extensions linearly disjoint from the compositum of a
prescribed finite extension and all earlier terms of the sequence.
The specialized parameters are distinct and the equations remain
minimal polynomials of the chosen generators.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial IntermediateField ValuationTheory.DiscreteValuationField

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω]

/-- Fried–Jarden, Corollary 18.2.7(b). A Hilbertian field containing
a primitive `n`-th root of unity has a linearly disjoint sequence of
cyclic Kummer extensions of degree `n` with distinct parameters. -/
theorem IsHilbertian.exists_kummer_sequence (hK : IsHilbertian K)
    (E : IntermediateField K Ω) [FiniteDimensional K E]
    {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    ∃ (a : ℕ → K) (L : ℕ → IntermediateField K Ω), Function.Injective a ∧
      ∀ i, FiniteDimensional K (L i) ∧ IsGalois K (L i) ∧
        Nonempty (Gal((L i)/K) ≃* Multiplicative (ZMod n)) ∧
        (∃ x : L i, x ^ n = algebraMap K (L i) (a i) ∧ K⟮x⟯ = ⊤ ∧
          minpoly K x = X ^ n - C (a i)) ∧
        (L i).LinearDisjoint ↥(E ⊔ ⨆ j < i, L j) := by
  let f := X ^ n - C (MvPolynomial.X () : MvPolynomial Unit K)
  have hd : 0 < f.natDegree := by
    unfold f
    rw [natDegree_X_pow_sub_C]
    exact NeZero.pos n
  obtain ⟨_, hs, ⟨e⟩⟩ := generic_kummer hζ
  obtain ⟨a, L, ha, hL⟩ := hK.exists_linearlyDisjoint_specializations E (fun _ ↦ f)
    (fun _ ↦ hs) (fun _ ↦ hd) (fun _ F _ ↦ kummer_stable hζ F)
  refine ⟨fun i ↦ a i (), L, ?_, fun i ↦ ?_⟩
  · exact fun i j hij ↦ ha (funext fun u ↦ by cases u; exact hij)
  obtain ⟨hf, hg, ⟨d⟩, hsp, ⟨x, hx⟩, hl⟩ := hL i
  have he : f.map (MvPolynomial.eval (a i)) = X ^ n - C (a i ()) := by
    unfold f
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, MvPolynomial.eval_X]
  rw [he] at hsp hx
  exact ⟨hf, hg, ⟨d.trans e⟩, ⟨x, primitive_kummer hζ (d.trans e) hsp hx⟩, hl⟩

/-- Fried–Jarden, Corollary 18.2.7(c). A Hilbertian field in
characteristic `p` has a linearly disjoint sequence of cyclic
Artin–Schreier extensions of degree `p` with distinct parameters. -/
theorem IsHilbertian.exists_artinSchreier_sequence (hK : IsHilbertian K)
    (E : IntermediateField K Ω) [FiniteDimensional K E]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] :
    ∃ (a : ℕ → K) (L : ℕ → IntermediateField K Ω), Function.Injective a ∧
      ∀ i, FiniteDimensional K (L i) ∧ IsGalois K (L i) ∧
        Nonempty (Gal((L i)/K) ≃* Multiplicative (ZMod p)) ∧
        (∃ x : L i, x ^ p - x = algebraMap K (L i) (a i) ∧ K⟮x⟯ = ⊤ ∧
          minpoly K x = artinSchreierPolynomial p (a i)) ∧
        (L i).LinearDisjoint ↥(E ⊔ ⨆ j < i, L j) := by
  let f := artinSchreierPolynomial p (MvPolynomial.X () : MvPolynomial Unit K)
  have hd : 0 < f.natDegree := by
    unfold f artinSchreierPolynomial
    rw [natDegree_sub_C, natDegree_X_pow_sub_X hp.out.one_lt]
    exact hp.out.pos
  obtain ⟨_, hs, ⟨e⟩⟩ := generic_artinSchreier K p
  obtain ⟨a, L, ha, hL⟩ := hK.exists_linearlyDisjoint_specializations E (fun _ ↦ f)
    (fun _ ↦ hs) (fun _ ↦ hd) (fun _ F _ ↦ artinSchreier_stable K p F)
  refine ⟨fun i ↦ a i (), L, ?_, fun i ↦ ?_⟩
  · exact fun i j hij ↦ ha (funext fun u ↦ by cases u; exact hij)
  obtain ⟨hf, hg, ⟨d⟩, hsp, ⟨x, hx⟩, hl⟩ := hL i
  have he : f.map (MvPolynomial.eval (a i)) = artinSchreierPolynomial p (a i ()) := by
    unfold f artinSchreierPolynomial
    rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C,
      MvPolynomial.eval_X]
  rw [he] at hsp hx
  exact ⟨hf, hg, ⟨d.trans e⟩, ⟨x, primitive_artinSchreier p (d.trans e) hsp hx⟩, hl⟩

end HilbertianFields
