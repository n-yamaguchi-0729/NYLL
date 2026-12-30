/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.RefinementDescent

/-!
# Transporting connecting maps under a change of sites

A map of coefficient sheaves across a morphism of sites is a map
to the direct image. A morphism of short complexes of this kind
induces a morphism on the presheaf cokernel sequences, without any
exactness hypothesis on direct image. Thus comparison of connecting
maps reduces to the corresponding calculation on presheaves.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace EtaleHomotopy.RefinementDescent

variable {A B R : Type*} [Category* A] [Category* B] [Category* R]
  [Abelian A] [Abelian B] [Abelian R]
  {C E : Type*} [Category* C] [Category* E] [Abelian C] [Abelian E]
  {i : C ⥤ A} {j : E ⥤ B} [i.Additive] [j.Additive]
  {P : B ⥤ A} [P.PreservesZeroMorphisms]
  {S : ShortComplex C} {T : ShortComplex E}
  (a : S.map i ⟶ (T.map j).map P)

/-- Map induced by a morphism of short complexes after replacing both
third terms by the appropriate presheaf cokernels. -/
def pullCokernelSequence :
    ShortComplex.cokernelSequence (i.map S.f) ⟶
      (ShortComplex.cokernelSequence (j.map T.f)).map P where
  τ₁ := a.τ₁
  τ₂ := a.τ₂
  τ₃ := cokernel.desc _ (a.τ₂ ≫ P.map (cokernel.π (j.map T.f))) (by
    have h : a.τ₁ ≫ P.map (j.map T.f) = i.map S.f ≫ a.τ₂ := a.comm₁₂
    erw [← Category.assoc, ← h, Category.assoc, ← P.map_comp, cokernel.condition,
      P.map_zero, comp_zero])
  comm₁₂ := a.comm₁₂
  comm₂₃ := (cokernel.π_desc _ _ _).symm

@[reassoc]
theorem pullCokernelComparison :
    comparison i S ≫ a.τ₃ = (pullCokernelSequence a).τ₃ ≫ P.map (comparison j T) := by
  apply (cancel_epi (cokernel.π (i.map S.f))).mp
  have h : cokernel.π (i.map S.f) ≫ (pullCokernelSequence a).τ₃ =
      a.τ₂ ≫ P.map (cokernel.π (j.map T.f)) := (pullCokernelSequence a).comm₂₃.symm
  erw [π_comparison_assoc, ← Category.assoc, h, Category.assoc, ← P.map_comp,
    π_comparison]
  exact a.comm₂₃.symm

variable [PreservesFiniteLimits i] [PreservesFiniteLimits j]
  {D : DeltaFunctor A R} {D' : DeltaFunctor B R}

/-- Descend compatibility with the connecting maps through the two
comparisons with the cokernel sequences. -/
theorem Vanishes.transferδ (h : Vanishes i D) (k : Vanishes j D')
    (hS : S.ShortExact) (hT : T.ShortExact) (n : ℕ)
    (β : ∀ {M : A} {N : B}, (M ⟶ P.obj N) → ((D.functor n).obj M ⟶ (D'.functor n).obj N))
    (b : (D.functor (n + 1)).obj (i.obj S.X₁) ⟶ (D'.functor (n + 1)).obj (j.obj T.X₁))
    (hβ : ∀ {M M' : A} {N N' : B} (l : M ⟶ M') (r : N ⟶ N') (u : M ⟶ P.obj N)
      (v : M' ⟶ P.obj N'), l ≫ v = u ≫ P.map r →
        (D.functor n).map l ≫ β v = β u ≫ (D'.functor n).map r)
    (hb : β (pullCokernelSequence a).τ₃ ≫ D'.δ (shortExact_cokernel j hT) n =
      D.δ (shortExact_cokernel i hS) n ≫ b) :
    β a.τ₃ ≫ k.δ hT n = h.δ hS n ≫ b := by
  have := h.isIso_comparison hS n
  apply (cancel_epi ((D.functor n).map (comparison i S))).mp
  erw [← Category.assoc, hβ _ _ _ _ (pullCokernelComparison a), Category.assoc,
    k.comparison_δ, h.comparison_δ_assoc]
  exact hb

end EtaleHomotopy.RefinementDescent
