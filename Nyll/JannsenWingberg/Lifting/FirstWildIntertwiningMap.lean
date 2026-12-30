/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.RepresentationTheory.Intertwining

/-! # Intertwining maps on the same first wild image -/

public section

namespace JannsenWingberg

/-- Linearizing a map on the given elementary wild image preserves its actual
conjugation formula. Surjectivity of the same two quotient maps supplies
equivariance on every element, with no change to either representation. -/
noncomputable def firstWildIntertwiningMapEquiv (p : ℕ)
    {T P W D V : Type*} [Group T] [Group P] [CommGroup W] [Group D]
    [AddCommGroup V] [Module (ZMod p) V] [Module (ZMod p) (Additive W)]
    (κ : T →* D) (hκ : Function.Surjective κ)
    (r : P →* W) (hr : Function.Surjective r) (a : T → P → P)
    (ρ : Representation (ZMod p) D (Additive W)) (σ : Representation (ZMod p) D V)
    (hρ : ∀ t x, ρ (κ t) (Additive.ofMul (r x)) = Additive.ofMul (r (a t x))) :
    {f : W →* Multiplicative V // ∀ t x,
      (f (r (a t x))).toAdd = σ (κ t) (f (r x)).toAdd} ≃ ρ.IntertwiningMap σ := by
  let eHom : (W →* Multiplicative V) ≃ (Additive W →ₗ[ZMod p] V) :=
    MonoidHom.toAdditiveLeft.trans (AddMonoidHom.toZModLinearMapEquiv p).toEquiv
  exact
    { toFun := fun f => (eHom f.val).intertwiningMap_of_isIntertwiningMap ρ σ (by
        intro δ y
        obtain ⟨t, rfl⟩ := hκ δ
        obtain ⟨x, hx⟩ := hr y.toMul
        have hy : Additive.ofMul (r x) = y := congrArg Additive.ofMul hx
        rw [← hy, hρ]
        exact f.property t x)
      invFun := fun f => ⟨eHom.symm f.toLinearMap, fun t x => by
        have hf : f (ρ (κ t) (Additive.ofMul (r x))) = σ (κ t) (f (Additive.ofMul (r x))) :=
          DFunLike.congr_fun (f.isIntertwining' (κ t)) (Additive.ofMul (r x))
        rw [hρ] at hf
        exact hf⟩
      left_inv := fun f => Subtype.ext (eHom.symm_apply_apply f.val)
      right_inv := fun f => Representation.IntertwiningMap.ext
        (eHom.apply_symm_apply f.toLinearMap) }

end JannsenWingberg
