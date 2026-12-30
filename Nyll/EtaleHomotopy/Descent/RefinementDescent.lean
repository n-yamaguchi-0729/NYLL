/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksCore.CategoryTheory.Abelian.DeltaFunctor.Basic
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Descent of connecting morphisms along a left exact functor

The inclusion of sheaves in presheaves is left exact. Its failure to
preserve an epimorphism is measured by the presheaf cokernel. If these
cokernels are acyclic in every degree, the comparison from the presheaf
cokernel of the first arrow of a short exact sequence to the last term
induces an isomorphism on cohomology. This transports connecting maps
to the category of sheaves.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace EtaleHomotopy.RefinementDescent

variable {C : Type*} [Category* C] [Abelian C] {A : Type*} [Category* A] [Abelian A]
  {B : Type*} [Category* B] [Abelian B] (i : C ⥤ A) [i.Additive] [PreservesFiniteLimits i]
  (D : DeltaFunctor A B) {S T : ShortComplex C}

/-- The defect of every epimorphism vanishes in all degrees of cohomology. -/
def Vanishes : Prop :=
  ∀ ⦃X Y : C⦄ (p : X ⟶ Y), Epi p → ∀ n, IsZero ((D.functor n).obj (cokernel (i.map p)))

omit [i.Additive] in
/-- The sequence ending in the cokernel of the image of the first map. -/
theorem shortExact_cokernel (hS : S.ShortExact) :
    (ShortComplex.cokernelSequence (i.map S.f)).ShortExact := by
  have := hS.mono_f
  exact ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _) (i.map_mono S.f)
    inferInstance

/-- Comparison between the two choices of the third term. -/
def comparison (S : ShortComplex C) : cokernel (i.map S.f) ⟶ i.obj S.X₃ :=
  cokernel.desc _ (i.map S.g) (S.map i).zero

omit [PreservesFiniteLimits i] in
@[reassoc]
theorem π_comparison (S : ShortComplex C) :
    cokernel.π (i.map S.f) ≫ comparison i S = i.map S.g :=
  cokernel.π_desc _ _ _

/-- The left exactness of the functor makes the comparison monic. -/
theorem mono_comparison (hS : S.ShortExact) : Mono (comparison i S) :=
  (hS.exact.map_of_mono_of_preservesKernel i hS.mono_f inferInstance).mono_cokernelDesc

/-- Functoriality of the short exact sequences formed with the cokernel. -/
def cokernelMap (φ : S ⟶ T) :
    ShortComplex.cokernelSequence (i.map S.f) ⟶ ShortComplex.cokernelSequence (i.map T.f) where
  τ₁ := i.map φ.τ₁
  τ₂ := i.map φ.τ₂
  τ₃ := cokernel.desc _ (i.map φ.τ₂ ≫ cokernel.π (i.map T.f)) (by
    erw [← Category.assoc, ← i.map_comp, ← φ.comm₁₂, i.map_comp, Category.assoc,
      cokernel.condition, comp_zero])
  comm₁₂ := by
    change i.map φ.τ₁ ≫ i.map T.f = i.map S.f ≫ i.map φ.τ₂
    rw [← i.map_comp, φ.comm₁₂, i.map_comp]
  comm₂₃ := (cokernel.π_desc _ _ _).symm

omit [PreservesFiniteLimits i] in
@[reassoc]
theorem comparison_naturality (φ : S ⟶ T) :
    comparison i S ≫ i.map φ.τ₃ = (cokernelMap i φ).τ₃ ≫ comparison i T := by
  apply (cancel_epi (cokernel.π (i.map S.f))).mp
  have w : cokernel.π (i.map S.f) ≫ (cokernelMap i φ).τ₃ =
      i.map φ.τ₂ ≫ cokernel.π (i.map T.f) := (cokernelMap i φ).comm₂₃.symm
  erw [π_comparison_assoc, ← Category.assoc, w, Category.assoc, π_comparison,
    ← i.map_comp, ← i.map_comp, φ.comm₂₃]

variable {i D}

/-- In the long exact sequence a zero third term in every degree makes
the first arrow an isomorphism in every degree. -/
private theorem isIso_map_f {R : ShortComplex A} (hR : R.ShortExact)
    (h : ∀ n, IsZero ((D.functor n).obj R.X₃)) (n : ℕ) : IsIso ((D.functor n).map R.f) := by
  have : Mono ((D.functor n).map R.f) := by
    cases n with
    | zero => exact D.mono_map_f hR
    | succ n => exact (D.exact_δ₂ hR n).mono_g ((h n).eq_of_src _ _)
  have : Epi ((D.functor n).map R.f) := (D.exact_map hR n).epi_f ((h n).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- The cokernel comparison induces an isomorphism on cohomology. -/
theorem Vanishes.isIso_comparison (h : Vanishes i D) (hS : S.ShortExact) (n : ℕ) :
    IsIso ((D.functor n).map (comparison i S)) := by
  have hR : (ShortComplex.cokernelSequence (comparison i S)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _)
      (mono_comparison i hS) inferInstance
  refine isIso_map_f hR (fun m ↦ ?_) n
  have hm := h S.g hS.epi_g m
  let e := eqToIso (congrArg (fun g ↦ cokernel g) (π_comparison i S).symm)
  exact hm.of_iso ((D.functor m).mapIso (e ≪≫ cokernelEpiComp (comparison i S) _).symm)

/-- The inverse of the comparison transfers the connecting morphism
from the cokernel sequence to the original short exact sequence. -/
def Vanishes.δ (h : Vanishes i D) (hS : S.ShortExact) (n : ℕ) :
    (D.functor n).obj (i.obj S.X₃) ⟶ (D.functor (n + 1)).obj (i.obj S.X₁) :=
  have := h.isIso_comparison hS n
  inv ((D.functor n).map (comparison i S)) ≫ D.δ (shortExact_cokernel i hS) n

@[reassoc]
theorem Vanishes.comparison_δ (h : Vanishes i D) (hS : S.ShortExact) (n : ℕ) :
    (D.functor n).map (comparison i S) ≫ h.δ hS n = D.δ (shortExact_cokernel i hS) n :=
  have := h.isIso_comparison hS n
  IsIso.hom_inv_id_assoc _ _

end EtaleHomotopy.RefinementDescent
