/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

/-!
# Lifting sections through the first Leray boundary

The four terms of the direct image sequence for an injective embedding
give two short exact sequences. Over a base of cohomological dimension
one they show both that the first boundary is onto on global sections
and that the same vanishing bound holds for the next syzygy.
-/

public section

universe w v u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace EtaleCohomology.Families

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- A four-term exact sequence starting with a monomorphism into an
injective. Here `U` is the object representing sections. -/
theorem lift_of_two_step_exact (U : C) {A I B D : C} [Injective I]
    (f : A ⟶ I) (g : I ⟶ B) (δ : B ⟶ D) [Mono f] [Epi δ]
    {hfg : f ≫ g = 0} {hgδ : g ≫ δ = 0}
    (h₁ : (ShortComplex.mk f g hfg).Exact)
    (h₂ : (ShortComplex.mk g δ hgδ).Exact)
    (hA : ∀ n, Subsingleton (Ext.{w} U A (n + 2)))
    (hD : ∀ n, Subsingleton (Ext.{w} U D (n + 2))) :
    (∀ x : U ⟶ D, ∃ y : U ⟶ B, y ≫ δ = x) ∧
      ∀ n, Subsingleton (Ext.{w} U B (n + 2)) := by
  let c := cokernel.desc f g hfg
  have hc : Mono c := h₁.mono_cokernelDesc
  have hδ : c ≫ δ = 0 := by
    rw [← cancel_epi (cokernel.π f), ← Category.assoc, cokernel.π_desc, hgδ, comp_zero]
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f)) inferInstance inferInstance
  let T := ShortComplex.mk c δ hδ
  let φ : ShortComplex.mk g δ hgδ ⟶ T :=
    { τ₁ := cokernel.π f
      τ₂ := 𝟙 B
      τ₃ := 𝟙 D
      comm₁₂ := by change cokernel.π f ≫ c = g ≫ 𝟙 _; rw [Category.comp_id, cokernel.π_desc]
      comm₂₃ := by change 𝟙 _ ≫ δ = δ ≫ 𝟙 _; rw [Category.comp_id, Category.id_comp] }
  have hT : T.ShortExact := ShortComplex.ShortExact.mk'
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp h₂) hc inferInstance
  have hC (n : ℕ) : Subsingleton (Ext.{w} U (cokernel f) (n + 1)) := by
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ U hS x rfl ((hA n).elim _ _)
    rw [Ext.eq_zero_of_injective y, Ext.zero_comp]
  constructor
  · intro x
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ U hT (Ext.mk₀ x) rfl ((hC 0).elim _ _)
    refine ⟨Ext.homEquiv₀ y, Ext.homEquiv₀.symm.injective ?_⟩
    change Ext.mk₀ (Ext.homEquiv₀ y ≫ δ) = Ext.mk₀ x
    rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply]
    exact hy
  · intro n
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₂ U hT x ((hD n).elim _ _)
    rw [(hC (n + 1)).elim y 0, Ext.zero_comp]

end EtaleCohomology.Families
