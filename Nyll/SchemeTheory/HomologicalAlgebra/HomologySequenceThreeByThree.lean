module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.CategoryTheory.Abelian.Refinements

/-! # Two successive connecting morphisms

Work degree by degree with generalized elements. After two epimorphic
refinements, a cycle in the bottom right has a lift to the centre whose
differential is a sum of two edge elements. The differential of this sum
vanishes, which gives the sign at the top left.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.HomologySequence

variable {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι}

private lemma factorAt {S : ShortComplex (HomologicalComplex C c)}
    (h : S.ShortExact) {A : C} {j : ι} (v : A ⟶ S.X₂.X j) (e : v ≫ S.g.f j = 0) :
    ∃ u : A ⟶ S.X₁.X j, u ≫ S.f.f j = v := by
  have := h.mono_f
  have : Mono (S.map (eval C c j)).f := by change Mono (S.f.f j); infer_instance
  have exactAt := h.exact.map (eval C c j)
  exact ⟨exactAt.lift v e, exactAt.lift_f v e⟩

/-- Compute the boundary and keep the representative for the next lift. -/
private lemma follow {S : ShortComplex (HomologicalComplex C c)}
    (h : S.ShortExact) {i j : ι} (rel : c.Rel i j) {A : C}
    (x : A ⟶ S.X₃.cycles i) (u : A ⟶ S.X₂.X i)
    (lift : u ≫ S.g.f i = x ≫ S.X₃.iCycles i) :
    ∃ y : A ⟶ S.X₁.cycles j,
      y ≫ S.X₁.iCycles j ≫ S.f.f j = u ≫ S.X₂.d i j ∧
      x ≫ S.X₃.homologyπ i ≫ h.δ i j rel = y ≫ S.X₁.homologyπ j := by
  have := h.mono_f
  have closed : (x ≫ S.X₃.iCycles i) ≫ S.X₃.d i j = 0 := by
    rw [Category.assoc, iCycles_d, comp_zero]
  obtain ⟨v, hv⟩ := factorAt h (u ≫ S.X₂.d i j) (by
    rw [Category.assoc, ← S.g.comm, ← Category.assoc, lift, closed])
  have dv : v ≫ S.X₁.d j (c.next j) = 0 := by
    rw [← cancel_mono (S.f.f (c.next j)), Category.assoc, ← S.f.comm,
      ← Category.assoc, hv, Category.assoc, d_comp_d, comp_zero, zero_comp]
  refine ⟨S.X₁.liftCycles v _ rfl dv, ?_, ?_⟩
  · rw [← Category.assoc, liftCycles_i, hv]
  · have start : S.X₃.liftCycles (x ≫ S.X₃.iCycles i) j (c.next_eq' rel) closed = x := by
      rw [← cancel_mono (S.X₃.iCycles i), liftCycles_i]
    have boundary := h.δ_eq i j rel _ closed u lift v hv (c.next j) rfl
    rw [start] at boundary
    exact boundary

/-- In a short exact grid the two iterated homology boundaries anticommute. -/
lemma δ_comp_δ_eq_neg (D : ShortComplex (ShortComplex (HomologicalComplex C c)))
    (h₁ : D.X₁.ShortExact) (h₂ : D.X₂.ShortExact) (h₃ : D.X₃.ShortExact)
    (h₁' : (D.map ShortComplex.π₁).ShortExact) (h₂' : (D.map ShortComplex.π₂).ShortExact)
    (h₃' : (D.map ShortComplex.π₃).ShortExact) (i j k : ι) (hij : c.Rel i j) (hjk : c.Rel j k) :
    h₃.δ i j hij ≫ h₁'.δ j k hjk = -(h₃'.δ i j hij ≫ h₁.δ j k hjk) := by
  have := h₂.epi_g
  have : Epi D.g.τ₃ := h₃'.epi_g
  have : Epi D.g.τ₁ := h₁'.epi_g
  have : Mono D.f.τ₂ := h₂'.mono_f
  have : Mono D.f.τ₃ := h₃'.mono_f
  have := h₁.mono_f
  obtain ⟨A, p, hp, u, hu⟩ := surjective_up_to_refinements_of_epi
    (D.X₂.g.f i ≫ D.g.τ₃.f i) (D.X₃.X₃.iCycles i)
  have bottom : D.g.τ₂.f i ≫ D.X₃.g.f i = D.X₂.g.f i ≫ D.g.τ₃.f i :=
    (eval C c i).congr_map D.g.comm₂₃
  obtain ⟨r, hr, row⟩ := follow h₃ hij p (u ≫ D.g.τ₂.f i)
    (by rw [Category.assoc, bottom, hu])
  obtain ⟨s, hs, col⟩ := follow h₃' hij p (u ≫ D.X₂.g.f i)
    (by change (u ≫ D.X₂.g.f i) ≫ D.g.τ₃.f i = _; rw [Category.assoc]; exact hu.symm)
  change p ≫ D.X₃.X₃.homologyπ i ≫ h₃'.δ i j hij = s ≫ D.X₁.X₃.homologyπ j at col
  obtain ⟨B, q, hq, a, ha⟩ := surjective_up_to_refinements_of_epi
    (D.g.τ₁.f j) (r ≫ D.X₃.X₁.iCycles j)
  have left : D.g.τ₁.f j ≫ D.X₃.f.f j = D.X₂.f.f j ≫ D.g.τ₂.f j :=
    (eval C c j).congr_map D.g.comm₁₂
  have split : (q ≫ u ≫ D.X₂.X₂.d i j - a ≫ D.X₂.f.f j) ≫ D.g.τ₂.f j = 0 := by
    rw [Preadditive.sub_comp, sub_eq_zero, Category.assoc q, Category.assoc u, Category.assoc a,
      ← D.g.τ₂.comm, ← left, ← Category.assoc a, ← ha]
    simp only [Category.assoc] at hr ⊢
    rw [hr]
  obtain ⟨b, hb⟩ := factorAt h₂' _ split
  change b ≫ D.f.τ₂.f j = q ≫ u ≫ D.X₂.X₂.d i j - a ≫ D.X₂.f.f j at hb
  have right : D.f.τ₂.f j ≫ D.X₂.g.f j = D.X₁.g.f j ≫ D.f.τ₃.f j :=
    (eval C c j).congr_map D.f.comm₂₃
  have zero : D.X₂.f.f j ≫ D.X₂.g.f j = 0 := (D.X₂.map (eval C c j)).zero
  have lift : b ≫ D.X₁.g.f j = (q ≫ s) ≫ D.X₁.X₃.iCycles j := by
    rw [← cancel_mono (D.f.τ₃.f j), Category.assoc, ← right, ← Category.assoc,
      hb, Preadditive.sub_comp, Category.assoc a, zero, comp_zero, sub_zero]
    change s ≫ D.X₁.X₃.iCycles j ≫ D.f.τ₃.f j = (u ≫ D.X₂.g.f i) ≫ D.X₂.X₃.d i j at hs
    simp only [Category.assoc, hs, Hom.comm]
  obtain ⟨z, hz, first⟩ := follow h₁' hjk (q ≫ r) a
    (by rw [Category.assoc]; exact ha.symm)
  obtain ⟨w, hw, second⟩ := follow h₁ hjk (q ≫ s) b lift
  change z ≫ D.X₁.X₁.iCycles k ≫ D.f.τ₁.f k = a ≫ D.X₂.X₁.d j k at hz
  have top : D.f.τ₁.f k ≫ D.X₂.f.f k = D.X₁.f.f k ≫ D.f.τ₂.f k :=
    (eval C c k).congr_map D.f.comm₁₂
  have sign : w = -z := by
    rw [← cancel_mono (D.X₁.X₁.iCycles k), ← cancel_mono (D.X₁.f.f k),
      ← cancel_mono (D.f.τ₂.f k), Preadditive.neg_comp, Preadditive.neg_comp,
      Preadditive.neg_comp, Category.assoc w, hw, Category.assoc, ← D.f.τ₂.comm,
      ← Category.assoc, hb, Preadditive.sub_comp]
    simp only [Category.assoc, d_comp_d, comp_zero, zero_sub, D.X₂.f.comm,
      ← top, reassoc_of% hz]
  rw [← cancel_epi (q ≫ p ≫ D.X₃.X₃.homologyπ i), Preadditive.comp_neg]
  simp only [Category.assoc, reassoc_of% row, reassoc_of% col]
  erw [← Category.assoc q r, first, ← Category.assoc q s, second, sign,
    Preadditive.neg_comp, neg_neg]
  rfl

end HomologicalComplex.HomologySequence
