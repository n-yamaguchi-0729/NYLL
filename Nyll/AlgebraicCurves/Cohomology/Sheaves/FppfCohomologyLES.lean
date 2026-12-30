/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Data.Int.Order.Units
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Finite

import Mathlib.GroupTheory.Coset.Card

/-!
# Exactness and change of coefficients on the fppf site

Mathlib supplies the long exact sequence of abelian sheaves. Its maps are
functorial on commutative squares, and the associated cohomology functor
transports an isomorphism in every degree.

For the integer Kummer calculation we count a kernel once. The first
isomorphism theorem gives the same cardinality for the quotient by powers.
-/

@[expose] public section

universe w' w v u

open CategoryTheory Abelian Limits

namespace FppfCohomologyLES

section GenericSite

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{w}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]

/-- The constant sheaf of integers, using a universe lift for its underlying abelian group. -/
noncomputable abbrev constIntSheaf : Sheaf J AddCommGrpCat.{w} :=
  (constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift ℤ))

variable {J}

theorem cohomology_exact_two {S : ShortComplex (Sheaf J AddCommGrpCat.{w})}
    (hS : S.ShortExact) (n : ℕ) :
    Function.Exact (Sheaf.H.map S.f n) (Sheaf.H.map S.g n) := by
  exact (ShortComplex.ab_exact_iff_function_exact _).mp
    (Sheaf.H.longSequence_exact₂' (J := J) hS n)

theorem cohomology_exact_three {S : ShortComplex (Sheaf J AddCommGrpCat.{w})}
    (hS : S.ShortExact) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    Function.Exact (Sheaf.H.map S.g n₀) (Sheaf.H.δ hS n₀ n₁ h) := by
  exact (ShortComplex.ab_exact_iff_function_exact _).mp
    (Sheaf.H.longSequence_exact₃' (J := J) hS n₀ n₁ h)

theorem cohomology_exact_one {S : ShortComplex (Sheaf J AddCommGrpCat.{w})}
    (hS : S.ShortExact) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    Function.Exact (Sheaf.H.δ hS n₀ n₁ h) (Sheaf.H.map S.f n₁) := by
  exact (ShortComplex.ab_exact_iff_function_exact _).mp
    (Sheaf.H.longSequence_exact₁' (J := J) hS n₀ n₁ h)

theorem cohomologyMap_zero_injective_of_mono {F G : Sheaf J AddCommGrpCat.{w}} (φ : F ⟶ G)
    [Mono φ] :
    Function.Injective (Sheaf.H.map φ 0) := by
  exact Ext.postcomp_mk₀_injective_of_mono
    (C := Sheaf J AddCommGrpCat.{w}) (M := F) (N := G) (constIntSheaf J) φ

theorem sixTermLES {S : ShortComplex (Sheaf J AddCommGrpCat.{w})} (hS : S.ShortExact) :
    Function.Injective (Sheaf.H.map S.f 0) ∧
    Function.Exact (Sheaf.H.map S.f 0) (Sheaf.H.map S.g 0) ∧
    Function.Exact (Sheaf.H.map S.g 0) (Sheaf.H.δ hS 0 1 rfl) ∧
    Function.Exact (Sheaf.H.δ hS 0 1 rfl) (Sheaf.H.map S.f 1) ∧
    Function.Exact (Sheaf.H.map S.f 1) (Sheaf.H.map S.g 1) := by
  have : Mono S.f := hS.mono_f
  exact ⟨cohomologyMap_zero_injective_of_mono S.f, cohomology_exact_two hS 0,
    cohomology_exact_three hS 0 1 rfl, cohomology_exact_one hS 0 1 rfl,
    cohomology_exact_two hS 1⟩

end GenericSite

section FppfSite

open AlgebraicGeometry

instance fppfSheavesIsGrothendieckAbelian :
    IsGrothendieckAbelian.{u + 1} (Sheaf Scheme.fppfTopology.{u} Ab.{u + 1}) := by
  have : EssentiallySmall.{u + 1} Scheme.{u} := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall Scheme.fppfTopology Ab.{u + 1}

end FppfSite

section ElementaryComputations

private theorem oddPower (p : ℕ) (hp : Odd p) (a : ℤˣ) :
    (powMonoidHom p : ℤˣ →* ℤˣ) a = a := by
  rw [powMonoidHom_apply, Int.units_pow_eq_pow_mod_two, Nat.odd_iff.mp hp, pow_one]

theorem intUnits_powMonoidHom_ker_of_odd (p : ℕ) (hp : Odd p) :
    (powMonoidHom p : ℤˣ →* ℤˣ).ker = ⊥ :=
  (MonoidHom.ker_eq_bot_iff _).mpr fun a b hab =>
    (oddPower p hp a).symm.trans (hab.trans (oddPower p hp b))

theorem intUnits_powMonoidHom_ker_two :
    (powMonoidHom 2 : ℤˣ →* ℤˣ).ker = ⊤ := by
  apply top_unique
  intro u _
  exact MonoidHom.mem_ker.mpr (Int.units_sq u)

theorem intUnits_powMonoidHom_range_of_odd (p : ℕ) (hp : Odd p) :
    (powMonoidHom p : ℤˣ →* ℤˣ).range = ⊤ := by
  apply top_unique
  exact fun u _ => ⟨u, oddPower p hp u⟩

theorem intUnits_powMonoidHom_range_two :
    (powMonoidHom 2 : ℤˣ →* ℤˣ).range = ⊥ := by
  apply bot_unique
  rintro _ ⟨u, rfl⟩
  exact Subgroup.mem_bot.mpr (Int.units_sq u)

theorem natCard_intUnits : Nat.card ℤˣ = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_units_int]

theorem natCard_intUnits_pthTorsion (p : ℕ) (hp : p.Prime) :
    Nat.card (powMonoidHom p : ℤˣ →* ℤˣ).ker = if p = 2 then 2 else 1 := by
  split_ifs with two
  · subst p
    rw [intUnits_powMonoidHom_ker_two, Subgroup.card_top, natCard_intUnits]
  · rw [intUnits_powMonoidHom_ker_of_odd p (hp.odd_of_ne_two two), Subgroup.card_bot]

private theorem cardCokernel {G : Type*} [CommGroup G] [Finite G] (f : G →* G) :
    Nat.card (G ⧸ f.range) = Nat.card f.ker := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := f.range))
  calc
    _ = Nat.card G := (Subgroup.card_eq_card_quotient_mul_card_subgroup f.range).symm
    _ = Nat.card (G ⧸ f.ker) * Nat.card f.ker :=
      Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
    _ = _ := by rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, mul_comm]

theorem natCard_intUnits_modPthPowers (p : ℕ) (hp : p.Prime) :
    Nat.card (ℤˣ ⧸ (powMonoidHom p : ℤˣ →* ℤˣ).range) = if p = 2 then 2 else 1 :=
  (cardCokernel (powMonoidHom p : ℤˣ →* ℤˣ)).trans (natCard_intUnits_pthTorsion p hp)

end ElementaryComputations

end FppfCohomologyLES

open CategoryTheory Abelian Limits

namespace FppfCohomologyLES

section GenericSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]

private theorem mapSquare {A B D E : Sheaf J AddCommGrpCat.{w}}
    {f : A ⟶ B} {g : D ⟶ E} {a : A ⟶ D} {b : B ⟶ E}
    (comm : a ≫ g = f ≫ b) (n : ℕ) :
    (Sheaf.H.map b n).comp (Sheaf.H.map f n) =
      (Sheaf.H.map g n).comp (Sheaf.H.map a n) := by
  apply AddMonoidHom.ext
  intro x
  exact (Sheaf.H.map_comp_apply (n := n) f b x).symm.trans
    ((congrArg (fun k => Sheaf.H.map k n x) comm.symm).trans (Sheaf.H.map_comp_apply
      (n := n) a g x))

theorem cohomologyLES_ladder {S₁ S₂ : ShortComplex (Sheaf J AddCommGrpCat.{w})}
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    (∀ x, Sheaf.H.map φ.τ₂ n₀ (Sheaf.H.map S₁.f n₀ x) =
        Sheaf.H.map S₂.f n₀ (Sheaf.H.map φ.τ₁ n₀ x)) ∧
    (∀ x, Sheaf.H.map φ.τ₃ n₀ (Sheaf.H.map S₁.g n₀ x) =
        Sheaf.H.map S₂.g n₀ (Sheaf.H.map φ.τ₂ n₀ x)) ∧
    (∀ x, Sheaf.H.δ hS₂ n₀ n₁ h (Sheaf.H.map φ.τ₃ n₀ x) =
        Sheaf.H.map φ.τ₁ n₁ (Sheaf.H.δ hS₁ n₀ n₁ h x)) :=
  ⟨fun x => DFunLike.congr_fun (mapSquare φ.comm₁₂ n₀) x,
    fun x => DFunLike.congr_fun (mapSquare φ.comm₂₃ n₀) x,
    Sheaf.H.δ_naturality (J := J) n₀ n₁ h hS₁ hS₂ φ⟩

theorem cohomologyMap_bijective_of_isIso {F G : Sheaf J AddCommGrpCat.{w}} (φ : F ⟶ G)
    [IsIso φ] (n : ℕ) :
    Function.Bijective (Sheaf.H.map φ n) := by
  exact ((Sheaf.functorH J n).mapIso (asIso φ)).addCommGroupIsoToAddEquiv.bijective

theorem cohomologyLES_iso_compatible {S₁ S₂ : ShortComplex (Sheaf J AddCommGrpCat.{w})}
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (e : S₁ ≅ S₂) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    Function.Bijective (Sheaf.H.map e.hom.τ₁ n₀) ∧
    Function.Bijective (Sheaf.H.map e.hom.τ₂ n₀) ∧
    Function.Bijective (Sheaf.H.map e.hom.τ₃ n₀) ∧
    (∀ x, Sheaf.H.map e.hom.τ₂ n₀ (Sheaf.H.map S₁.f n₀ x) =
        Sheaf.H.map S₂.f n₀ (Sheaf.H.map e.hom.τ₁ n₀ x)) ∧
    (∀ x, Sheaf.H.map e.hom.τ₃ n₀ (Sheaf.H.map S₁.g n₀ x) =
        Sheaf.H.map S₂.g n₀ (Sheaf.H.map e.hom.τ₂ n₀ x)) ∧
    (∀ x, Sheaf.H.δ hS₂ n₀ n₁ h (Sheaf.H.map e.hom.τ₃ n₀ x) =
        Sheaf.H.map e.hom.τ₁ n₁ (Sheaf.H.δ hS₁ n₀ n₁ h x)) :=
  ⟨cohomologyMap_bijective_of_isIso e.hom.τ₁ n₀,
    cohomologyMap_bijective_of_isIso e.hom.τ₂ n₀,
    cohomologyMap_bijective_of_isIso e.hom.τ₃ n₀,
    cohomologyLES_ladder hS₁ hS₂ e.hom n₀ n₁ h⟩

theorem cohomologyδ_conj_of_iso {S₁ S₂ : ShortComplex (Sheaf J AddCommGrpCat.{w})}
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (e : S₁ ≅ S₂) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (x : Ext (constIntSheaf J) S₁.X₃ n₀) :
    Sheaf.H.δ hS₁ n₀ n₁ h x =
      Sheaf.H.map e.inv.τ₁ n₁ (Sheaf.H.δ hS₂ n₀ n₁ h (Sheaf.H.map e.hom.τ₃ n₀ x)) := by
  have eq := Sheaf.H.δ_naturality (J := J) n₀ n₁ h hS₂ hS₁ e.inv (Sheaf.H.map e.hom.τ₃ n₀ x)
  rw [← Sheaf.H.map_comp_apply, ← ShortComplex.comp_τ₃, Iso.hom_inv_id,
    ShortComplex.id_τ₃, Sheaf.H.map_id_apply] at eq
  exact eq

end GenericSite

end FppfCohomologyLES
