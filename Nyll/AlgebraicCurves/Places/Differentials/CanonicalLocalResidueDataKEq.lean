/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Residues.Basic
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Places.Evaluation.RationalPlaceValues
public import Nyll.AlgebraicCurves.Places.Basic
import Nyll.AlgebraicCurves.Differentials.Residues.Construction

/-! # Uniqueness of normalized residues at a rational place

The pole submodules exhaust the function field. Agreement on each level
therefore determines the underlying linear map.
-/

public section

open AlgebraicCurve

namespace AlgebraicCurves.Places.Proofs.Place_canonicalLocalResidueDataK_eq
namespace AlgebraicCurve.Place.S8b

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem evalAt_add' (v : Place K F) (hv : v.IsRational) {f g : F}
    (hf : f ∈ v.toValuationSubring) (hg : g ∈ v.toValuationSubring) :
    v.evalAt (f + g) = v.evalAt f + v.evalAt g := by
  exact map_add (v.regularEvaluation hv) ⟨f, hf⟩ ⟨g, hg⟩

theorem res_eq_of_le_ord (v : Place K F) (hv : v.IsRational) (d₁ d₂ : v.CanonicalLocalResidueDataK)
  :
    ∀ n : ℕ, ∀ f : F, f ≠ 0 → -(n : ℤ) ≤ v.ord f → d₁.res f = d₂.res f := by
  intro n f nz bound
  exact v.canonicalLocalResidueDataK_agree_on_poleSubmodule_of_surj hv d₁ d₂ n
    ((v.mem_poleSubmodule_iff_ord nz).mpr bound)

end AlgebraicCurve.Place.S8b
end AlgebraicCurves.Places.Proofs.Place_canonicalLocalResidueDataK_eq

namespace AlgebraicCurve.Place

theorem canonicalLocalResidueDataK_eq
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (hv : v.IsRational) (d₁ d₂ : v.CanonicalLocalResidueDataK) :
    d₁ = d₂ := by
  have agree : d₁.res = d₂.res := by
    apply LinearMap.ext
    intro f
    obtain ⟨n, mem⟩ := v.exists_mem_poleSubmodule f
    exact v.canonicalLocalResidueDataK_agree_on_poleSubmodule_of_surj hv d₁ d₂ n mem
  cases d₁ with
  | mk a ha =>
    cases d₂ with
    | mk b hb =>
      have eq : a = b := by
        obtain ⟨f, _⟩ := a
        obtain ⟨g, _⟩ := b
        change f = g at agree
        cases agree
        rfl
      cases eq
      rfl

end AlgebraicCurve.Place
