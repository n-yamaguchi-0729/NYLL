/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.PolynomialGaloisGroup

/-!
# Comparing the permutation actions of two polynomial Galois groups

To identify Galois groups with their actions on roots it suffices to
match the permutations induced on the roots in both directions. One
can check the target permutations in any normal splitting extension.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial

variable {F K : Type*} [Field F] [Field K]

/-- The Galois groups of the two polynomials are isomorphic as permutation
groups on their respective roots in their splitting fields. -/
def SameGaloisAction (p : F[X]) (q : K[X]) : Prop :=
  ∃ (e : p.Gal ≃* q.Gal) (r : p.rootSet p.SplittingField ≃ q.rootSet q.SplittingField),
    ∀ (σ : p.Gal) (x : p.rootSet p.SplittingField), r (σ • x) = e σ • r x

namespace SameGaloisAction

variable {p : F[X]} {q : K[X]}

/-- Forget the action to obtain an abstract Galois group isomorphism. -/
theorem nonempty_mulEquiv (h : SameGaloisAction p q) : Nonempty (p.Gal ≃* q.Gal) := by
  obtain ⟨e, _⟩ := h
  exact ⟨e⟩

private theorem ext_gal {σ τ : p.Gal}
    (h : ∀ x : p.rootSet p.SplittingField, σ • x = τ • x) : σ = τ :=
  Polynomial.Gal.ext p fun x hx ↦ congrArg Subtype.val (h ⟨x, hx⟩)

/-- A bijection identifying the two sets of Galois permutations automatically
identifies their group structures by faithfulness. -/
theorem of_permutations (r : p.rootSet p.SplittingField ≃ q.rootSet q.SplittingField)
    (h₁ : ∀ σ : p.Gal, ∃ τ : q.Gal, ∀ x, r (σ • x) = τ • r x)
    (h₂ : ∀ τ : q.Gal, ∃ σ : p.Gal, ∀ x, r (σ • x) = τ • r x) :
    SameGaloisAction p q := by
  choose e he using h₁
  have hext {τ τ' : q.Gal} (h : ∀ x, τ • r x = τ' • r x) : τ = τ' := by
    apply ext_gal
    intro y
    obtain ⟨x, rfl⟩ := r.surjective y
    exact h x
  let φ : p.Gal →* q.Gal :=
    { toFun := e
      map_one' := hext fun x ↦ by rw [← he, one_smul, one_smul]
      map_mul' σ τ := hext fun x ↦ by rw [← he, mul_smul, he, he, mul_smul] }
  have hbij : Function.Bijective φ := by
    constructor
    · intro σ τ h
      apply ext_gal
      intro x
      apply r.injective
      rw [he, he, show e σ = e τ from h]
    · intro τ
      obtain ⟨σ, hσ⟩ := h₂ τ
      exact ⟨σ, hext fun x ↦ (he σ x).symm.trans (hσ x)⟩
  exact ⟨MulEquiv.ofBijective φ hbij, r, he⟩

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Fact (q.map (algebraMap K Ω)).Splits]

/-- One can compare the permutations with those of an ambient normal
extension in which the second polynomial splits. -/
theorem of_normal_extension [Normal K Ω]
    (r : p.rootSet p.SplittingField ≃ q.rootSet Ω)
    (h₁ : ∀ σ : p.Gal, ∃ τ : Gal(Ω/K), ∀ x, τ (r x).val = (r (σ • x)).val)
    (h₂ : ∀ τ : Gal(Ω/K), ∃ σ : p.Gal, ∀ x, τ (r x).val = (r (σ • x)).val) :
    SameGaloisAction p q := by
  let e := Polynomial.Gal.rootsEquivRootsAux q Ω
  let a := r.trans e.symm
  have he (x) : e (a x) = r x := e.apply_symm_apply _
  have h (σ : p.Gal) (τ : Gal(Ω/K)) (hc : ∀ x, τ (r x).val = (r (σ • x)).val) (x) :
      a (σ • x) = Polynomial.Gal.restrict q Ω τ • a x := by
    apply e.injective
    apply Subtype.ext
    have hres : (e (Polynomial.Gal.restrict q Ω τ • a x)).val = τ (e (a x)).val :=
      AlgEquiv.restrictNormal_commutes τ q.SplittingField (a x).val
    rw [hres, he, he, hc]
  apply of_permutations a
  · intro σ
    obtain ⟨τ, hτ⟩ := h₁ σ
    exact ⟨_, h σ τ hτ⟩
  · intro τ
    obtain ⟨g, rfl⟩ := Polynomial.Gal.restrict_surjective q Ω τ
    obtain ⟨σ, hσ⟩ := h₂ g
    exact ⟨σ, h σ g hσ⟩

end SameGaloisAction

end HilbertianFields
