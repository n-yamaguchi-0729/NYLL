/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! # Presenting a localized affine chart by its bounded-pole basis -/

@[expose] public section

noncomputable section

open MvPolynomial TensorProduct

namespace AlgebraicGeometry

/-- Once the original affine generators are in the span of the bounded
family after scalar extension, that family gives an actual finite presentation
of the scalar-extended chart. The tensor equivalence is evaluated on the
original affine generators, so the presentation uses their literal pullbacks. -/
theorem exists_affinePresentation_of_tensorGenerators_mem_span
    {R S A A' I : Type*} [CommRing R] [CommRing S] [IsNoetherianRing S]
    [CommRing A] [CommRing A'] [Algebra R S] [Algebra R A]
    [Algebra R A'] [Algebra S A'] [Finite I]
    (g : A →ₐ[R] A') (e : S ⊗[R] A ≃ₐ[S] A')
    (he : ∀ x, e ((1 : S) ⊗ₜ[R] x) = g x)
    (s : Finset A) (hgen : Algebra.adjoin R (↑s : Set A) = ⊤) (b : I → A)
    (hSpan : ∀ x ∈ s, g x ∈ Submodule.span S (Set.range (g ∘ b))) :
    ∃ relations : Finset (MvPolynomial I S),
      Function.Surjective (aeval (g ∘ b) : MvPolynomial I S →ₐ[S] A') ∧
        RingHom.ker (aeval (g ∘ b) : MvPolynomial I S →ₐ[S] A').toRingHom =
          Ideal.span (↑relations : Set (MvPolynomial I S)) := by
  classical
  let j : A → S ⊗[R] A := fun x => (1 : S) ⊗ₜ[R] x
  have hTensor : Algebra.adjoin S (j '' (↑s : Set A)) = ⊤ :=
    Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := S) (↑s : Set A) hgen
  have hImage : e.toAlgHom '' (j '' (↑s : Set A)) = g '' (↑s : Set A) := by
    rw [Set.image_image]
    exact Set.image_congr (fun x _ => he x)
  have hS : Algebra.adjoin S (g '' (↑s : Set A)) = ⊤ := by
    rw [← hImage, Algebra.adjoin_image, hTensor, Algebra.map_top, AlgHom.range_eq_top]
    exact e.surjective
  have hSubmodule : Submodule.span S (Set.range (g ∘ b)) ≤
      (Algebra.adjoin S (Set.range (g ∘ b))).toSubmodule :=
    Algebra.span_le_adjoin S _
  let f : MvPolynomial I S →ₐ[S] A' := aeval (g ∘ b)
  have hSurj : Function.Surjective f := by
    apply (AlgHom.range_eq_top f).mp
    change (aeval (g ∘ b)).range = ⊤
    rw [← Algebra.adjoin_range_eq_range_aeval]
    apply top_unique
    rw [← hS]
    apply Algebra.adjoin_le
    rintro _ ⟨x, hx, rfl⟩
    exact hSubmodule (hSpan x hx)
  obtain ⟨relations, hRelations⟩ := IsNoetherian.noetherian (RingHom.ker f.toRingHom)
  exact ⟨relations, hSurj, hRelations.symm⟩

end AlgebraicGeometry
