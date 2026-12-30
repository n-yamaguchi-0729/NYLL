/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-! # Indexing the rational points of a finite intersection -/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits NeronModelInfra TopologicalSpace

universe u

private theorem enumerateFinitePoints {K : Type u} [Field K] [IsAlgClosed K]
    {P : Scheme.{u}} (f : P ⟶ Spec (.of K)) [LocallyOfFiniteType f] {s : ℕ}
    (size : Nat.card P = s) (pos : 0 < s) :
    ∃ e : Fin s ≃ SchemeHomOver (𝟙 (Spec (.of K))) f,
      Function.Bijective (fun i => (e i).val (IsLocalRing.closedPoint K)) := by
  have : Finite P := Nat.finite_of_card_ne_zero (size.trans_ne pos.ne')
  have : JacobsonSpace P := LocallyOfFiniteType.jacobsonSpace f
  have : DiscreteTopology P := inferInstance
  let e : closedPoints P ≃ P :=
    Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, fun x => ⟨⟨x, isClosed_singleton⟩, rfl⟩⟩
  let a := (pointEquivClosedPoint f).trans e
  let index := (Finite.equivFin P).trans (finCongr size)
  exact ⟨index.symm.trans a.symm, a.bijective.comp (index.symm.trans a.symm).bijective⟩

theorem exists_rationalPoint_enumeration_of_natCard_pullback_eq
    (κ : Type u) [Field κ] [IsAlgClosed κ]
    {X C₁ C₂ : Scheme.{u}} (x : X ⟶ Spec (.of κ))
    {c₁ : C₁ ⟶ Spec (.of κ)} {c₂ : C₂ ⟶ Spec (.of κ)} [LocallyOfFiniteType c₁] [LocallyOfFiniteType
      c₂]
    (i₁ : SchemeHomOver c₁ x)
      (i₂ : SchemeHomOver c₂ x) [IsClosedImmersion i₁.val] [IsClosedImmersion
      i₂.val]
    (s : ℕ) (hs : Nat.card ↥(pullback i₁.val i₂.val) = s) (hs0 : 0 < s) :
    ∃ (p₁ : Fin s → SchemeHomOver (𝟙 (Spec (.of κ))) c₁) (p₂ : Fin s → SchemeHomOver (𝟙 (Spec (.of
      κ))) c₂),
      (Function.Injective fun j => (p₁ j).val.base (IsLocalRing.closedPoint κ)) ∧
      (∀ j, (p₁ j).val ≫ i₁.val = (p₂ j).val ≫ i₂.val) ∧
      ∀ (q₁ : C₁) (q₂ : C₂), i₁.val.base q₁ = i₂.val.base q₂ →
        ∃ j, q₁ = (p₁ j).val.base (IsLocalRing.closedPoint κ) ∧ q₂ = (p₂ j).val.base
          (IsLocalRing.closedPoint κ) := by
  let l := pullback.fst i₁.val i₂.val
  let r := pullback.snd i₁.val i₂.val
  let p := l ≫ c₁
  have rp : r ≫ c₂ = p := by
    calc
      _ = r ≫ i₂.val ≫ x := congrArg (fun a => r ≫ a) i₂.property.symm
      _ = l ≫ i₁.val ≫ x := by
        unfold l r
        rw [← Category.assoc, ← pullback.condition, Category.assoc]
      _ = p := congrArg (fun a => l ≫ a) i₁.property
  obtain ⟨e, inj, onto⟩ := enumerateFinitePoints p hs hs0
  refine ⟨fun j => schemeHomOverComp (e j) ⟨l, rfl⟩,
    fun j => schemeHomOverComp (e j) ⟨r, rp⟩, l.isClosedEmbedding.injective.comp inj, ?_, ?_⟩
  · intro j
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun a => (e j).val ≫ a) (pullback.condition (f := i₁.val) (g := i₂.val))).trans
        (Category.assoc _ _ _).symm)
  · intro u v same
    obtain ⟨z, hz, hz'⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := i₁.val) (g := i₂.val) u v same
    obtain ⟨j, rfl⟩ := onto z
    exact ⟨j, hz.symm, hz'.symm⟩

end AlgebraicGeometry
