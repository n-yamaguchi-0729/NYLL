/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Algebra.Subalgebra.Directed
import StacksFrontier.Algebra.Category.CommAlgCat.CoconeOfRingCocone
import StacksFrontier.RingTheory.Flat.FibreCriterionNilpotent
import StacksFrontier.RingTheory.Flat.LocalizationAlgebra
import StacksFrontier.RingTheory.Flat.Stratification

/-!
# Finite subalgebras with flat base change

Stacks Tag 05LT applied to the directed family of finitely generated subalgebras
containing a given finite set.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

private theorem flatAtPrimesOver_bot_iff
    {R₀ B₀ A : Type*} [CommRing R₀] [CommRing B₀] [CommRing A]
    [Algebra R₀ B₀] [Algebra R₀ A] :
    Module.IsFlatAtPrimesOver (R := R₀) (S := B₀) (M := B₀) ⊥ A ⊥ ↔
      Module.Flat A (A ⊗[R₀] B₀) := by
  let T := B₀ ⊗[R₀] A
  let : Algebra A T := Algebra.TensorProduct.rightAlgebra
  let e : T ⊗[B₀] B₀ ≃ₗ[A] A ⊗[R₀] B₀ :=
    ((TensorProduct.AlgebraTensorModule.rid B₀ T T).restrictScalars A).trans
      (Algebra.TensorProduct.commRight R₀ A B₀).symm.toLinearEquiv
  constructor
  · intro h
    apply (Module.Flat.equiv_iff e).mp
    refine Module.flat_of_isLocalized_maximal (R := A) T (T ⊗[B₀] B₀)
      (fun q _ ↦ LocalizedModule q.primeCompl (T ⊗[B₀] B₀))
      (fun q _ ↦ LocalizedModule.mkLinearMap q.primeCompl (T ⊗[B₀] B₀)) ?_
    intro q hq
    exact h q hq.isPrime (by simp only [Ideal.map_bot, Ideal.add_eq_sup, sup_bot_eq, bot_le])
  · intro h q hq _
    have : Module.Flat A (T ⊗[B₀] B₀) := (Module.Flat.equiv_iff e).mpr h
    exact flat_of_isLocalizedModule_of_flat_tower (R := A) (M := T ⊗[B₀] B₀) q.primeCompl
      (M' := LocalizedModule q.primeCompl (T ⊗[B₀] B₀))
      (LocalizedModule.mkLinearMap q.primeCompl (T ⊗[B₀] B₀))

/-- A flat finitely presented base change descends to a finitely generated subalgebra
containing any prescribed finite subset. -/
theorem Module.Flat.exists_fg_subalgebra_flat_tensorProduct
    {R₀ R B₀ : Type*} [CommRing R₀] [CommRing R] [CommRing B₀]
    [Algebra R₀ R] [Algebra R₀ B₀] [Algebra.FinitePresentation R₀ B₀]
    [Module.Flat R (R ⊗[R₀] B₀)] (s : Finset R) :
    ∃ R₁ : Subalgebra R₀ R, R₁.FG ∧ (↑s : Set R) ⊆ R₁ ∧ Module.Flat R₁ (R₁ ⊗[R₀] B₀) := by
  classical
  let J := {E : Subalgebra R₀ R // E.FG ∧ (s : Set R) ⊆ E}
  let : Nonempty J :=
    ⟨⟨Algebra.adjoin R₀ (s : Set R), Subalgebra.fg_adjoin_finset s, Algebra.subset_adjoin⟩⟩
  let : IsDirectedOrder J :=
    ⟨fun E F ↦ ⟨⟨E.val ⊔ F.val, E.property.1.sup F.property.1,
        E.property.2.trans (show E.val ≤ E.val ⊔ F.val from le_sup_left)⟩,
      (show E.val ≤ E.val ⊔ F.val from le_sup_left),
      (show F.val ≤ E.val ⊔ F.val from le_sup_right)⟩⟩
  let F : J ⥤ CommAlgCat R₀ :=
    { obj := fun E ↦ CommAlgCat.of R₀ E.val
      map := fun f ↦ CommAlgCat.ofHom (Subalgebra.inclusion (leOfHom f)) }
  let c : Cocone F :=
    { pt := CommAlgCat.of R₀ R
      ι.app := fun E ↦ CommAlgCat.ofHom E.val.val }
  let D : J → Subalgebra R₀ R := Subtype.val
  have dir : Directed (· ≤ ·) D := fun i j => exists_ge_ge i j
  have covers (r : R) : ∃ i, r ∈ D i := by
    let E : J := ⟨Algebra.adjoin R₀ ((insert r s : Finset R) : Set R),
      Subalgebra.fg_adjoin_finset _, fun _ hr ↦ Algebra.subset_adjoin (Finset.mem_insert_of_mem hr)⟩
    exact ⟨E, Algebra.subset_adjoin (Finset.mem_insert_self r s)⟩
  have all : ⊤ ≤ iSup D := by
    intro r _
    obtain ⟨i, hi⟩ := covers r
    exact le_iSup D i hi
  have hc : IsColimit c := by
    let maps (t : Cocone F) (i : J) : D i →ₐ[R₀] t.pt := (t.ι.app i).hom
    have compat (t : Cocone F) (i j : J) (h : D i ≤ D j) :
        maps t i = (maps t j).comp (Subalgebra.inclusion h) :=
      congrArg CommAlgCat.Hom.hom (t.w (homOfLE (show i ≤ j from h))).symm
    let lift (t : Cocone F) := Subalgebra.iSupLift D dir (maps t) (compat t) ⊤ all
    let incl : R →ₐ[R₀] (⊤ : Subalgebra R₀ R) :=
      (AlgHom.id R₀ R).codRestrict _ fun _ => trivial
    refine ⟨fun t => CommAlgCat.ofHom ((lift t).comp incl), ?_, ?_⟩
    · intro t i
      apply CommAlgCat.hom_ext
      ext x
      exact Subalgebra.iSupLift_mk D (dir := dir) (f := maps t) (hf := compat t)
        (hT := all) (i := i) x trivial
    · intro t m hm
      apply CommAlgCat.hom_ext
      ext x
      obtain ⟨i, hi⟩ := covers x
      exact (ConcreteCategory.congr_hom (hm i) (⟨x, hi⟩ : D i)).trans
        (Subalgebra.iSupLift_mk D (dir := dir) (f := maps t) (hf := compat t)
          (hT := all) (i := i) ⟨x, hi⟩ trivial).symm
  have : IsLocalization (⊥ : Submonoid B₀) B₀ := IsLocalization.self bot_le
  have hB : (algebraMap R₀ B₀).EssentiallyOfFinitePresentation :=
    RingHom.EssentiallyOfFinitePresentation.of_isLocalization (C := B₀) ⊥
  obtain ⟨E, hE⟩ := Module.exists_isFlatAtPrimesOver_of_isColimit (M := B₀) (⊥ : Ideal B₀)
    hB F c hc (fun _ ↦ ⊥) (fun _ ↦ le_of_eq Ideal.map_bot) (by
      simp only [Ideal.map_bot, iSup_bot]
      exact flatAtPrimesOver_bot_iff.mpr inferInstance)
  exact ⟨E.val, E.property.1, E.property.2, flatAtPrimesOver_bot_iff.mp hE⟩
