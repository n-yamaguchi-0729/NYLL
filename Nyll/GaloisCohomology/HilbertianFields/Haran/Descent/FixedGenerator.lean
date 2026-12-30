/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.PrimitiveElement

/-!
# Generating a finite extension from a fixed field

For an action on a finite extension, an element with trivial stabilizer
generates the extension over the fixed field. If the extension is
separable, a single invariant element generates that fixed field.
-/

@[expose] public section

namespace HilbertianFields.Haran

open IntermediateField

variable {A F G : Type*} [Field A] [Field F] [Algebra A F] [Group G] [FiniteDimensional A F]

/-- An element with trivial stabilizer is primitive over the fixed field. -/
theorem adjoin_fixedField_eq_top (ρ : G →* Gal(F/A)) {a : F}
    (ha : ∀ g : G, ρ g a = a → g = 1) :
    adjoin (fixedField ρ.range) {a} = ⊤ := by
  let M := fixedField ρ.range
  have : IsGalois M F := IsGalois.of_fixed_field F ρ.range
  have h : (adjoin M {a}).fixingSubgroup = ⊥ := by
    apply bot_unique
    intro σ hσ
    obtain ⟨⟨τ, hτ⟩, rfl⟩ := (subgroupEquivAlgEquiv ρ.range).surjective σ
    have hfix : τ a = a :=
      ((adjoin M {a}).mem_fixingSubgroup_iff _).mp hσ a (mem_adjoin_simple_self M a)
    obtain ⟨g, rfl⟩ := hτ
    change subgroupEquivAlgEquiv ρ.range _ = 1
    rw [← map_one (subgroupEquivAlgEquiv ρ.range)]
    exact congrArg _ (Subtype.ext (show ρ g = 1 by rw [ha g hfix, map_one]))
  change adjoin M {a} = ⊤
  rw [← IsGalois.fixedField_fixingSubgroup (adjoin M {a}), h, fixedField_bot]

/-- A primitive element of the fixed field together with a point of
trivial stabilizer generates a finite separable extension. -/
theorem exists_fixed_generator_pair [Algebra.IsSeparable A F]
    (ρ : G →* Gal(F/A)) {a : F} (ha : ∀ g : G, ρ g a = a → g = 1) :
    ∃ z : F, A⟮z⟯ = fixedField ρ.range ∧ A⟮z, a⟯ = ⊤ := by
  let M := fixedField ρ.range
  obtain ⟨z, hz⟩ := Field.exists_primitive_element A M
  have he : A⟮(z : F)⟯ = M := by rw [← lift_adjoin_simple, hz, lift_top]
  refine ⟨z, he, ?_⟩
  have ht := adjoin_fixedField_eq_top ρ ha
  rw [← Set.singleton_union, adjoin_union, he, ← restrictScalars_adjoin_eq_sup]
  exact (congrArg (restrictScalars A) ht).trans restrictScalars_top

end HilbertianFields.Haran
