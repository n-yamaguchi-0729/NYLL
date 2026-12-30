/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Kummer.Concrete.GaloisClosureTransport
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.Group.Subgroup.Map

/-! # Fixed-root depth under the same field and Galois-group comparison -/

public section

namespace JannsenWingberg.CyclotomicMarking

variable {K L M : Type*} [Field K] [Field L] [Field M]
  [Algebra K L] [Algebra K M]

/-- Exact fixed-root depth is preserved by the actual conjugation map of
the supplied field equivalence and the same subgroup-image identity. -/
theorem fixedRootDepth_closureTransport (t : L ≃ₐ[K] M)
    (P : Subgroup Gal(L/K)) (W : Subgroup Gal(M/K))
    (hMap : P.map (KummerTheory.galoisClosureTransport t).toMulEquiv.toMonoidHom = W)
    (p s : ℕ)
    (hFixed : ∀ n ≤ s, ∀ η : M, IsPrimitiveRoot η (p ^ n) → ∀ g ∈ W, g η = η)
    (hMoved : ∃ η : M, IsPrimitiveRoot η (p ^ (s + 1)) ∧ ∃ g ∈ W, g η ≠ η) :
    (∀ n ≤ s, ∀ ζ : L, IsPrimitiveRoot ζ (p ^ n) → ∀ g ∈ P, g ζ = ζ) ∧
      (∃ ζ : L, IsPrimitiveRoot ζ (p ^ (s + 1)) ∧ ∃ g ∈ P, g ζ ≠ ζ) := by
  constructor
  · intro n hn ζ hζ g hg
    have hη : IsPrimitiveRoot (t ζ) (p ^ n) := hζ.map_of_injective t.injective
    have hgImage : KummerTheory.galoisClosureTransport t g ∈ W :=
      hMap ▸ (show KummerTheory.galoisClosureTransport t g ∈
        P.map (KummerTheory.galoisClosureTransport t).toMulEquiv.toMonoidHom from ⟨g, hg, rfl⟩)
    have hEval : KummerTheory.galoisClosureTransport t g (t ζ) = t (g ζ) := by
      rw [KummerTheory.galoisClosureTransport_apply, t.symm_apply_apply]
    exact t.injective (hEval.symm.trans (hFixed n hn _ hη _ hgImage))
  · obtain ⟨η, hη, γ, hγ, hMove⟩ := hMoved
    have hγImage : γ ∈ P.map (KummerTheory.galoisClosureTransport t).toMulEquiv.toMonoidHom :=
      hMap.symm ▸ hγ
    obtain ⟨g, hg, heg⟩ := hγImage
    have hζ : IsPrimitiveRoot (t.symm η) (p ^ (s + 1)) :=
      hη.map_of_injective t.symm.injective
    refine ⟨t.symm η, hζ, g, hg, ?_⟩
    intro hFix
    apply hMove
    calc
      γ η = KummerTheory.galoisClosureTransport t g η :=
        (congrArg (fun σ : Gal(M/K) => σ η) heg).symm
      _ = t (g (t.symm η)) := KummerTheory.galoisClosureTransport_apply t g η
      _ = t (t.symm η) := congrArg t hFix
      _ = η := t.apply_symm_apply η

end JannsenWingberg.CyclotomicMarking
