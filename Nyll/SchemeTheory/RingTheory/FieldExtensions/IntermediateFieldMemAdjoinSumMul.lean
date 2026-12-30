/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Data.Fin.Tuple.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.Bertini
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniChartFunctionField

/-!
# Separable elements over a generic linear form

Apply Stacks 0G4D with the image of the ground field inside the coefficient
field. This permits the ground field to live in a different universe.
-/

@[expose] public section

namespace IntermediateField

attribute [local instance 2000] Algebra.toSMul

universe u v

private theorem pair_independent {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x : Fin n → Ω} {a b : Ω}
    (h : AlgebraicIndependent k (Fin.snoc (Fin.snoc x a) b)) :
    AlgebraicIndependent k (Sum.elim x (Bool.rec a b)) := by
  let j : Fin n ⊕ Bool → Fin (n + 2) :=
    Sum.elim (fun i => i.castSucc.castSucc)
      (fun c => if c then Fin.last (n + 1) else (Fin.last n).castSucc)
  have inj : Function.Injective j := by
    rintro (i | b) (l | c) eq
    · apply congrArg Sum.inl
      exact Fin.castSucc_injective _ (Fin.castSucc_injective _ eq)
    · cases c
      · exact (Fin.castSucc_ne_last i (Fin.castSucc_injective _ eq)).elim
      · exact (Fin.castSucc_ne_last i.castSucc eq).elim
    · cases b
      · exact (Fin.castSucc_ne_last l (Fin.castSucc_injective _ eq.symm)).elim
      · exact (Fin.castSucc_ne_last l.castSucc eq.symm).elim
    · cases b <;> cases c
      · rfl
      · exact (Fin.castSucc_ne_last (Fin.last n) eq).elim
      · exact (Fin.castSucc_ne_last (Fin.last n) eq.symm).elim
      · rfl
  have comp : Sum.elim x (Bool.rec a b) = Fin.snoc (Fin.snoc x a) b ∘ j := by
    funext i
    rcases i with i | t
    · simp only [Function.comp_apply, j, Sum.elim_inl, Fin.snoc_castSucc]
    · cases t
      · change a = Fin.snoc (α := fun _ : Fin (n + 2) => Ω)
          (Fin.snoc (α := fun _ : Fin (n + 1) => Ω) x a) b (Fin.last n).castSucc
        rw [Fin.snoc_castSucc, Fin.snoc_last]
      · change b = Fin.snoc (α := fun _ : Fin (n + 2) => Ω)
          (Fin.snoc (α := fun _ : Fin (n + 1) => Ω) x a) b (Fin.last (n + 1))
        rw [Fin.snoc_last]
  rw [comp]
  exact h.comp j inj

private theorem ground_irreducible {k K : Type*} [Field k] [Field K] [Algebra k K]
    (hsc : ∀ θ : K, IsSeparable k θ → θ ∈ (⊥ : IntermediateField k K)) :
    Algebra.IsGeometricallyIrreducible (⊥ : IntermediateField k K) K := by
  let F : IntermediateField k K := ⊥
  apply (separableClosure.eq_bot_iff_geometricallyIrreducible F K).mp
  apply bot_unique
  intro y hy
  have sep : IsSeparable k y := IsSeparable.tower_top k (show IsSeparable F y from hy)
  exact mem_bot.mpr ⟨⟨y, hsc y sep⟩, rfl⟩

theorem mem_adjoin_sum_mul_of_isSeparable_of_algebraicIndependent
    {k : Type u} {K : Type v} [Field k] [Infinite k] [Field K] [Algebra k K]
    (hfg : (⊤ : IntermediateField k K).FG)
    (hsc : ∀ θ : K, IsSeparable k θ → θ ∈ (⊥ : IntermediateField k K))
    {n : ℕ} (g : Fin (n + 1) → K) (c : Fin (n + 1) → k)
    (x : Fin (n + 1) → FractionRing (MvPolynomial (Fin (n + 1)) K))
    (hx : ∀ i, x i = algebraMap (MvPolynomial (Fin (n + 1)) K) _ (MvPolynomial.X i))
    (hind : AlgebraicIndependent k
      (Fin.snoc (Fin.snoc x (∑ i, algebraMap K _ (g i) * x i)) (algebraMap K _ (∑ i, c i • g i))))
    (θ : FractionRing (MvPolynomial (Fin (n + 1)) K))
    (hθ : IsSeparable
      (IntermediateField.adjoin k (Set.range x ∪ {∑ i, algebraMap K _ (g i) * x i})) θ) :
    θ ∈ IntermediateField.adjoin k (Set.range x ∪ {∑ i, algebraMap K _ (g i) * x i}) := by
  let Ω := FractionRing (MvPolynomial (Fin (n + 1)) K)
  let F : IntermediateField k K := ⊥
  let _ : Algebra F Ω := ((algebraMap K Ω).comp (algebraMap F K)).toAlgebra
  have : IsScalarTower F K Ω :=
    IsScalarTower.of_algebraMap_eq (R := F) (S := K) (A := Ω) fun _ => rfl
  have : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq (R := k) (S := F) (A := Ω) fun a =>
    IsScalarTower.algebraMap_apply k K Ω a
  have hfg' : (⊤ : IntermediateField F K).FG :=
    FG.of_restrictScalars (K := k) (by rw [restrictScalars_top]; exact hfg)
  let e : k ≃ₐ[k] F := (botEquiv k K).symm
  have commute : algebraMap k Ω = (algebraMap F Ω) ∘ e := by
    funext a
    exact IsScalarTower.algebraMap_apply k F Ω a
  have pair := pair_independent hind
  have over := pair.ringHom_of_comp_eq e (RingHom.id Ω) e.surjective
    (fun _ _ eq => eq) (RingHom.ext fun a => (congrFun commute a).symm)
  have gen : adjoin K (Set.range x) = ⊤ := by
    rw [funext hx]
    exact Algebra.adjoin_range_algebraMap_X_eq_top K Ω
  have ind : AlgebraicIndependent K x := by
    rw [funext hx]
    exact Algebra.algebraicIndependent_algebraMap_X K Ω
  let S : Set Ω := Set.range x ∪ {∑ i, algebraMap K Ω (g i) * x i}
  have irr : Algebra.IsGeometricallyIrreducible (adjoin F S) Ω := by
    refine Algebra.isGeometricallyIrreducible_adjoin_linearCombination F K Ω _ (Nat.succ_pos n)
      x g gen ind (ground_irreducible hsc) hfg' (fun i => e (c i)) ?_
    simp only [map_sum, Algebra.smul_def, map_mul] at over
    simp only [map_mul]
    exact over
  have same : adjoin k S = (adjoin F S).restrictScalars k :=
    restrictScalars_adjoin_of_algEquiv e commute S
  change IsSeparable (adjoin k S) θ at hθ
  change θ ∈ adjoin k S
  rw [same] at hθ ⊢
  have belongs : θ ∈ separableClosure (adjoin F S) Ω := hθ
  rw [(separableClosure.eq_bot_iff_geometricallyIrreducible _ _).mpr irr] at belongs
  obtain ⟨a, ha⟩ := mem_bot.mp belongs
  rw [← ha]
  exact a.property

end IntermediateField
