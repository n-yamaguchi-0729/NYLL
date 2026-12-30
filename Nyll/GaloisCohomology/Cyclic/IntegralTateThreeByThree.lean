module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.GaloisCohomology.Cyclic.IntegralTateExactness
public import Nyll.SchemeTheory.HomologicalAlgebra.HomologySequenceThreeByThree

/-!
# The two corner connecting maps in integral Tate cohomology

Applying the actual Tate complex to a diagram of representations transports
the sign rule for connecting maps to the original integral Tate groups.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory

namespace IntegralGroupCohomology.Universe

variable {G : Type u} [Group G] [Fintype G]

omit [Fintype G] in
private theorem mapped_corners
    (F : Rep.{v} ℤ G ⥤ CochainComplex (ModuleCat.{max u v} (ULift.{max u v} ℤ)) ℤ)
    [F.PreservesZeroMorphisms]
    (preserves : ∀ S : ShortComplex (Rep.{v} ℤ G), S.ShortExact → (S.map F).ShortExact)
    (D : ShortComplex (ShortComplex (Rep.{v} ℤ G)))
    (h₁ : D.X₁.ShortExact) (h₂ : D.X₂.ShortExact) (h₃ : D.X₃.ShortExact)
    (h₁' : (D.map ShortComplex.π₁).ShortExact)
    (h₂' : (D.map ShortComplex.π₂).ShortExact)
    (h₃' : (D.map ShortComplex.π₃).ShortExact) (n : ℤ) :
    integerScalars.map ((preserves D.X₃ h₃).δ n (n + 1) rfl) ≫
      integerScalars.map ((preserves (D.map ShortComplex.π₁) h₁').δ (n + 1) (n + 1 + 1) rfl) =
    -(integerScalars.map ((preserves (D.map ShortComplex.π₃) h₃').δ n (n + 1) rfl) ≫
      integerScalars.map ((preserves D.X₁ h₁).δ (n + 1) (n + 1 + 1) rfl)) := by
  let P := F.mapShortComplex
  let : P.PreservesZeroMorphisms :=
    ⟨fun _ _ => by apply ShortComplex.hom_ext <;> exact F.map_zero _ _⟩
  have corners := HomologicalComplex.HomologySequence.δ_comp_δ_eq_neg (D.map P)
    (preserves D.X₁ h₁) (preserves D.X₂ h₂) (preserves D.X₃ h₃)
    (preserves (D.map ShortComplex.π₁) h₁') (preserves (D.map ShortComplex.π₂) h₂')
    (preserves (D.map ShortComplex.π₃) h₃') n (n + 1) (n + 1 + 1) rfl rfl
  rw [← Functor.map_comp, ← Functor.map_comp, corners, Functor.map_neg]

private theorem tateδ_as_map {S : ShortComplex (Rep.{v} ℤ G)} (hs : S.ShortExact) (i : ℤ)
    (h : (S.map (nativeFunctor G ⋙
      tateComplexFunctor (ULift.{max u v} ℤ) (ULift.{v} G))).ShortExact) :
    tateδ hs i = integerScalars.map (h.δ i (i + 1) rfl) := by
  rfl

/-- In a `3 × 3` diagram with short exact rows and columns, the two composites
of original integral Tate connecting maps to the opposite corner anticommute. -/
theorem tateδ_comp_δ_eq_neg (D : ShortComplex (ShortComplex (Rep.{v} ℤ G)))
    (h₁ : D.X₁.ShortExact) (h₂ : D.X₂.ShortExact) (h₃ : D.X₃.ShortExact)
    (h₁' : (D.map ShortComplex.π₁).ShortExact)
    (h₂' : (D.map ShortComplex.π₂).ShortExact)
    (h₃' : (D.map ShortComplex.π₃).ShortExact) (n : ℤ) :
    tateδ h₃ n ≫ tateδ h₁' (n + 1) = -(tateδ h₃' n ≫ tateδ h₁ (n + 1)) := by
  let U := nativeFunctor.{u, v} G
  let T := tateComplexFunctor (ULift.{max u v} ℤ) (ULift.{v} G)
  let F := U ⋙ T
  have preserves (S : ShortComplex (Rep.{v} ℤ G)) (hs : S.ShortExact) :
      (S.map F).ShortExact :=
    (ShortComplex.map_comp S U T).symm ▸
      TateCohomology.map_tateComplexFunctor_shortExact (native_shortExact hs)
  rw [tateδ_as_map h₃ n (preserves _ h₃), tateδ_as_map h₁' _ (preserves _ h₁'),
    tateδ_as_map h₃' n (preserves _ h₃'), tateδ_as_map h₁ _ (preserves _ h₁)]
  exact mapped_corners F preserves D h₁ h₂ h₃ h₁' h₂' h₃' n

end IntegralGroupCohomology.Universe
