/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.WayOutPairing
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.CupPairingNondegenerate
import Mathlib.Algebra.Module.ZMod

/-!
# Detecting extension by the boundary at finite level

Take the open-closed sequence for the constant sheaf. A class on the open
extends if and only if it pairs trivially with the connecting image of the
boundary. The test takes values in top cohomology itself. In particular one
does not have to normalize the dualizing trace across coefficient changes.
-/

public section

open CategoryTheory CategoryTheory.Abelian

namespace EtaleCohomology.Duality

variable {ℓ n : ℕ} [Fact ℓ.Prime]

private theorem detect_quotient {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (h : ∀ x : B, ℓ ^ n • x = 0) {v : B} (hv : v ∉ f.range) :
    ∃ χ : B →+ ZMod (ℓ ^ n), χ v ≠ 0 ∧ ∀ a, χ (f a) = 0 := by
  let π := QuotientAddGroup.mk' f.range
  have hπ : ∀ x : B ⧸ f.range, ℓ ^ n • x = 0 := by
    intro x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective f.range x
    rw [← map_nsmul, h, map_zero]
  let _ : Module (ZMod (ℓ ^ n)) (B ⧸ f.range) := AddCommGroup.zmodModule hπ
  have hv' : π v ≠ 0 := fun e => hv ((QuotientAddGroup.eq_zero_iff _).mp e)
  obtain ⟨χ, hχ⟩ := Ext.exists_addMonoidHom_zmodPow_apply_ne_zero (p := ℓ) (m := n) hv'
  refine ⟨χ.comp π, hχ, fun a => ?_⟩
  have ha : π (f a) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨a, rfl⟩
  rw [AddMonoidHom.comp_apply, ha, map_zero]

variable {C : Type*} [Category* C] [Abelian C] [HasExt C]
    {S : ShortComplex C} {O D : C} {N m s : ℕ}

/-- A perfect trace identifies the annihilator of the connecting image
with the image of restriction. Only the open group must have bounded exponent. -/
theorem exists_extension_iff_boundary_zero (hs : S.ShortExact)
    {t : Ext O D N →+ ZMod (ℓ ^ n)}
    (hJ : Ext.IsDualityPerfect O D N t S.X₁)
    (hX : Ext.IsDualityPerfect O D N t S.X₂)
    (hm : s + 1 + m = N) (h : ∀ x : Ext S.X₁ D m, ℓ ^ n • x = 0)
    (v : Ext S.X₁ D m) :
    (∃ w : Ext S.X₂ D m, (Ext.mk₀ S.f).comp w (zero_add m) = v) ↔
      ∀ b : Ext O S.X₃ s, (b.comp hs.extClass rfl).comp v hm = 0 := by
  constructor
  · rintro ⟨w, rfl⟩ b
    rw [← Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero,
      hs.extClass_comp, Ext.comp_zero, Ext.zero_comp]
  intro hv
  let r := (Ext.mk₀ S.f).precomp D (zero_add m)
  change v ∈ r.range
  by_contra he
  obtain ⟨χ, hχ, hr⟩ := detect_quotient r h he
  obtain ⟨z, hz⟩ := (hJ _ _ hm).surjective χ
  have hf : z.comp (Ext.mk₀ S.f) (add_zero _) = 0 := by
    apply (hX _ _ hm).injective
    rw [map_zero]
    ext w
    rw [Ext.dualityPairing_apply, Ext.comp_assoc_of_second_deg_zero]
    change Ext.dualityPairing O D N t S.X₁ hm z (r w) = 0
    rw [hz, hr]
  obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₁ O hs z hf rfl
  apply hχ
  rw [← hz, Ext.dualityPairing_apply, ← hb, hv, map_zero]

end EtaleCohomology.Duality
