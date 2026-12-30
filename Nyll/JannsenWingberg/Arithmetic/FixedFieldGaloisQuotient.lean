/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # The Galois group of a fixed preimage as a quotient of the marking group -/

public section

namespace JannsenWingberg.Arithmetic

variable {K Ω T : Type*} [Field K] [Field Ω] [Algebra K Ω] [Normal K Ω] [Group T]

/-- On the fixed field of a preimage, the canonical Galois quotient of the
marking group acts by restricting the original section. -/
theorem exists_fixedFieldGaloisQuotient
    (π : Gal(Ω/K) →* T) (s : T →* Gal(Ω/K)) (hs : π.comp s = MonoidHom.id T)
    (J : Subgroup T) [J.Normal] (E : IntermediateField K Ω)
    [Normal K E] (hFix : E.fixingSubgroup = J.comap π) :
    ∃ e : (T ⧸ J) ≃* Gal(E/K),
      ∀ t : T, e (QuotientGroup.mk' J t) = AlgEquiv.restrictNormalHom E (s t) := by
  let r : Gal(Ω/K) →* Gal(E/K) := AlgEquiv.restrictNormalHom E
  let q := r.comp s
  have hs' (t : T) : π (s t) = t := DFunLike.congr_fun hs t
  have hr : r.ker = J.comap π := E.restrictNormalHom_ker.trans hFix
  have hker : J = q.ker := by
    ext t
    change t ∈ J ↔ s t ∈ r.ker
    rw [hr, Subgroup.mem_comap, hs']
  have hq : Function.Surjective q := by
    intro σ
    obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective Ω σ
    refine ⟨π g, ?_⟩
    have hg : s (π g) / g ∈ r.ker := by
      rw [hr, Subgroup.mem_comap, map_div, hs', div_self']
      exact J.one_mem
    have hrg := MonoidHom.mem_ker.mp hg
    rw [map_div] at hrg
    exact div_eq_one.mp hrg
  exact ⟨QuotientGroup.liftEquiv J hq hker, fun _ => rfl⟩

end JannsenWingberg.Arithmetic
