/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.RefinementDescent

/-!
# Restricting the presheaf long exact sequence to sheaves

When the defects of epimorphisms have zero cohomology, the comparison
isomorphism transports all three stretches of the long exact sequence.
The resulting δ-functor has the original functors on the nose.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace EtaleHomotopy.RefinementDescent.Vanishes

variable {C : Type*} [Category* C] [Abelian C] {A : Type*} [Category* A] [Abelian A]
  {B : Type*} [Category* B] [Abelian B] {i : C ⥤ A} [i.Additive] [PreservesFiniteLimits i]
  {D : DeltaFunctor A B} (h : Vanishes i D) {S T : ShortComplex C}

/-- The transported connecting maps are natural for morphisms of exact sequences. -/
@[reassoc]
theorem δ_naturality (hS : S.ShortExact) (hT : T.ShortExact) (φ : S ⟶ T) (n : ℕ) :
    (D.functor n).map (i.map φ.τ₃) ≫ h.δ hT n =
      h.δ hS n ≫ (D.functor (n + 1)).map (i.map φ.τ₁) := by
  have := h.isIso_comparison hS n
  apply (cancel_epi ((D.functor n).map (comparison i S))).mp
  erw [h.comparison_δ_assoc, ← Category.assoc, ← Functor.map_comp, comparison_naturality,
    Functor.map_comp, Category.assoc, h.comparison_δ]
  exact D.δ_naturality (shortExact_cokernel i hS) (shortExact_cokernel i hT) (cokernelMap i φ) n

@[reassoc]
theorem map_g_δ (hS : S.ShortExact) (n : ℕ) :
    (D.functor n).map (i.map S.g) ≫ h.δ hS n = 0 := by
  rw [← π_comparison i S, Functor.map_comp, Category.assoc, h.comparison_δ]
  exact D.map_g_δ (shortExact_cokernel i hS) n

@[reassoc]
theorem δ_map_f (hS : S.ShortExact) (n : ℕ) :
    h.δ hS n ≫ (D.functor (n + 1)).map (i.map S.f) = 0 := by
  have := h.isIso_comparison hS n
  apply (cancel_epi ((D.functor n).map (comparison i S))).mp
  rw [h.comparison_δ_assoc, comp_zero]
  exact D.δ_map_f (shortExact_cokernel i hS) n

include h in
/-- Exactness of the three terms of the same degree. -/
theorem exact_map (hS : S.ShortExact) (n : ℕ) : (S.map (i ⋙ D.functor n)).Exact := by
  have := h.isIso_comparison hS n
  let e := asIso ((D.functor n).map (comparison i S))
  refine ShortComplex.exact_of_iso ?_ (D.exact_map (shortExact_cokernel i hS) n)
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
    e ?_ ?_
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · change 𝟙 _ ≫ (D.functor n).map (i.map S.g) =
      (D.functor n).map (cokernel.π (i.map S.f)) ≫ (D.functor n).map (comparison i S)
    rw [Category.id_comp, ← Functor.map_comp, π_comparison]

/-- Exactness at the source of the connecting morphism. -/
theorem exact_δ₁ (hS : S.ShortExact) (n : ℕ) :
    (ShortComplex.mk _ _ (h.map_g_δ hS n)).Exact := by
  have := h.isIso_comparison hS n
  let e := asIso ((D.functor n).map (comparison i S))
  refine ShortComplex.exact_of_iso ?_ (D.exact_δ₁ (shortExact_cokernel i hS) n)
  refine ShortComplex.isoMk (Iso.refl _) e
    (Iso.refl _) ?_ ?_
  · change 𝟙 _ ≫ (D.functor n).map (i.map S.g) =
      (D.functor n).map (cokernel.π (i.map S.f)) ≫ (D.functor n).map (comparison i S)
    rw [Category.id_comp, ← Functor.map_comp, π_comparison]
  · exact (h.comparison_δ hS n).trans (Category.comp_id _).symm

/-- Exactness at the target of the connecting morphism. -/
theorem exact_δ₂ (hS : S.ShortExact) (n : ℕ) :
    (ShortComplex.mk _ _ (h.δ_map_f hS n)).Exact := by
  have := h.isIso_comparison hS n
  let e := asIso ((D.functor n).map (comparison i S))
  refine ShortComplex.exact_of_iso ?_ (D.exact_δ₂ (shortExact_cokernel i hS) n)
  refine ShortComplex.isoMk e
    (Iso.refl _) (Iso.refl _) ?_ ?_
  · exact (h.comparison_δ hS n).trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- Restriction of a δ-functor along a left exact functor whose
epimorphism defects have zero cohomology. -/
def restrict : DeltaFunctor C B where
  functor n := i ⋙ D.functor n
  δ hS n := h.δ hS n
  map_g_δ hS n := h.map_g_δ hS n
  δ_map_f hS n := h.δ_map_f hS n
  mono_map_f hS := D.mono_map_f (shortExact_cokernel i hS)
  exact_map hS n := h.exact_map hS n
  exact_δ₁ hS n := h.exact_δ₁ hS n
  exact_δ₂ hS n := h.exact_δ₂ hS n
  δ_naturality hS hT φ n := h.δ_naturality hS hT φ n

end EtaleHomotopy.RefinementDescent.Vanishes
