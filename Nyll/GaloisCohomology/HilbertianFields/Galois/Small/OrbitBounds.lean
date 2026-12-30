/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Nyll.ProCGroups.FiniteGeneration.CharacteristicChainsAndIndices

/-!
# Small groups and stabilizers in an ultrapower

A finite orbit under all coordinatewise actions bounds the orbit sizes
at almost every index. If the group is small and the stabilizers are
open, the stabilizers must then be constant on an ultrafilter set.
-/

@[expose] public section

namespace HilbertianFields

open Filter MulAction ProCGroups.FiniteGeneration

variable {I G X : Type*} [Group G] [MulAction G X] (D : Ultrafilter I)

/-- Finite orbit in an ultrapower under coordinatewise transformations
implies a uniform bound for the orbit sizes at almost every index. -/
theorem eventually_orbit_bounded (x : I → X)
    (h : (Set.range fun σ : I → G ↦
      ((fun i ↦ σ i • x i) : Germ D.toFilter X)).Finite) :
    ∃ n : ℕ, ∀ᶠ i in D.toFilter, Finite (orbit G (x i)) ∧ Nat.card (orbit G (x i)) ≤ n := by
  let u := fun σ : I → G ↦ ((fun i ↦ σ i • x i) : Germ D.toFilter X)
  let S := Set.range u
  have : Finite S := h
  have hr (a : S) : ∃ σ, u σ = a.val := a.property
  choose r hr using hr
  have hc : ∀ᶠ i in D.toFilter, ∀ g : G, ∃ a : S, r a i • x i = g • x i := by
    by_contra hn
    have hb := Ultrafilter.eventually_not.mpr hn
    have hall (i : I) (hi : ¬ ∀ g : G, ∃ a : S, r a i • x i = g • x i) :
        ∃ g : G, ¬ ∃ a : S, r a i • x i = g • x i := not_forall.mp hi
    choose! σ hσ using hall
    let a : S := ⟨u σ, σ, rfl⟩
    have he : ∀ᶠ i in D.toFilter, r a i • x i = σ i • x i := Germ.coe_eq.mp (hr a)
    obtain ⟨i, hi, hi'⟩ := (hb.and he).exists
    exact hσ i hi ⟨a, hi'⟩
  refine ⟨Nat.card S, hc.mono fun i hi ↦ ?_⟩
  let f : S → orbit G (x i) := fun a ↦ ⟨r a i • x i, r a i, rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨_, g, rfl⟩
    obtain ⟨a, ha⟩ := hi g
    exact ⟨a, Subtype.ext ha⟩
  exact ⟨Finite.of_surjective f hf, Nat.card_le_card_of_surjective f hf⟩

variable [TopologicalSpace G]

/-- Smallness also bounds the number of open subgroups with any given
upper bound on their finite index. -/
theorem finite_openSubgroups_of_bounded_index (h : HasFiniteOpenSubgroupsOfIndex G) (n : ℕ) :
    {H : Subgroup G | IsOpen (H : Set G) ∧ Finite (G ⧸ H) ∧ Nat.card (G ⧸ H) ≤ n}.Finite := by
  apply ((Set.finite_Iic n).biUnion (fun m _ ↦ h m)).subset
  intro H hH
  exact Set.mem_iUnion₂.mpr ⟨_, hH.2.2, hH.1, hH.2.1, rfl⟩

/-- In a small group acting with open stabilizers, a finite orbit under
all coordinatewise actions forces one stabilizer to occur almost everywhere. -/
theorem eventually_stabilizer_eq_of_finite_orbit (h : HasFiniteOpenSubgroupsOfIndex G)
    (x : I → X) (ho : ∀ i, IsOpen (stabilizer G (x i) : Set G))
    (hf : (Set.range fun σ : I → G ↦
      ((fun i ↦ σ i • x i) : Germ D.toFilter X)).Finite) :
    ∃ i₀, ∀ᶠ i in D.toFilter, stabilizer G (x i) = stabilizer G (x i₀) := by
  obtain ⟨n, hn⟩ := eventually_orbit_bounded D x hf
  have he : ∀ᶠ i in D.toFilter, ∃ H ∈
      {H : Subgroup G | IsOpen (H : Set G) ∧ Finite (G ⧸ H) ∧ Nat.card (G ⧸ H) ≤ n},
      stabilizer G (x i) = H := by
    refine hn.mono fun i hi ↦ ?_
    let e := orbitEquivQuotientStabilizer G (x i)
    have : Finite (orbit G (x i)) := hi.1
    exact ⟨_, ⟨ho i, Finite.of_equiv _ e, (Nat.card_congr e).symm.trans_le hi.2⟩, rfl⟩
  obtain ⟨H, _, hH⟩ :=
    (Ultrafilter.eventually_exists_mem_iff (finite_openSubgroups_of_bounded_index h n)).mp he
  obtain ⟨i₀, hi₀⟩ := hH.exists
  exact ⟨i₀, hH.mono fun _ hi ↦ hi.trans hi₀.symm⟩

end HilbertianFields
