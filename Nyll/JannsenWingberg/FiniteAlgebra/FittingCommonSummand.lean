/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RepresentationTheory.Intertwining
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Nilpotent.Basic

/-! # A common smaller summand from the Fitting decomposition -/

public section

namespace Representation

universe u v w x y

variable {k : Type u} [Field k] {G : Type v} [Monoid G]
variable {U : Type w} {V : Type x} {W : Type y} [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
variable {ρ : Representation k G U} {σ : Representation k G V} {τ : Representation k G W}

/-- A split pair of maps with (r_1 i_1+r_2 i_2=1) either identifies the source
with the second target of equal size or gives the source and the first target a
common direct summand with strictly smaller source complement. -/
theorem equiv_or_exists_commonSummand_of_splitPair [Finite U] [Finite W]
    (i₁ : ρ.IntertwiningMap σ) (i₂ : ρ.IntertwiningMap τ)
    (r₁ : σ.IntertwiningMap ρ) (r₂ : τ.IntertwiningMap ρ)
    (hSplit : ∀ x, r₁ (i₁ x) + r₂ (i₂ x) = x) (hCard : Nat.card U = Nat.card W) :
    Nonempty (ρ.Equiv τ) ∨
      ∃ (C K : Subrepresentation ρ) (L : Subrepresentation σ),
        Nonempty ((C.toRepresentation.prod K.toRepresentation).Equiv ρ) ∧
        Nonempty ((C.toRepresentation.prod L.toRepresentation).Equiv σ) ∧
        Nat.card K.toSubmodule < Nat.card U := by
  let a : ρ.IntertwiningMap ρ := r₁.comp i₁
  let a₀ : Module.End k U := a.toLinearMap
  let : IsArtinian k U := isArtinian_of_finite
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
    (a₀.eventually_isCompl_ker_pow_range_pow.and a₀.eventually_iInf_range_pow_eq)
  have hStable : LinearMap.range (a₀ ^ (n + 1)) = LinearMap.range (a₀ ^ n) :=
    ((hn (n + 1) (Nat.le_succ n)).2).symm.trans (hn n le_rfl).2
  have hPow (m : ℕ) : (a ^ m).toLinearMap = a₀ ^ m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, IntertwiningMap.coe_mul, ih, pow_succ]
  let C := (a ^ n).range
  let K := (a ^ n).ker
  let C₀ := C.toSubmodule
  let K₀ := K.toSubmodule
  have hFit : IsCompl K₀ C₀ := by
    change IsCompl (LinearMap.ker (a ^ n).toLinearMap) (LinearMap.range (a ^ n).toLinearMap)
    rw [hPow]
    exact (hn n le_rfl).1
  by_cases hC : C₀ = ⊥
  · left
    have hNil : IsNilpotent a₀ := by
      refine ⟨n, LinearMap.range_eq_bot.mp ?_⟩
      rw [← hPow n]
      exact hC
    have hR : r₂.toLinearMap.comp i₂.toLinearMap = 1 - a₀ := by
      apply LinearMap.ext
      intro x
      change r₂ (i₂ x) = x - a x
      exact eq_sub_of_add_eq ((add_comm _ _).trans (hSplit x))
    have hInj : Function.Injective i₂ := by
      have h := (Module.End.isUnit_iff (1 - a₀)).mp hNil.isUnit_one_sub
      rw [← hR] at h
      intro x y hxy
      apply h.injective
      exact congrArg r₂ hxy
    exact ⟨i₂.ofBijective (hInj.bijective_of_nat_card_le hCard.ge)⟩
  · right
    let ρC := C.toRepresentation
    let ρK := K.toRepresentation
    let eu : (ρC.prod ρK).Equiv ρ :=
      Representation.Equiv.mk (C₀.prodEquivOfIsCompl K₀ hFit.symm) fun g =>
        LinearMap.ext fun x => (map_add (ρ g) (x.1 : U) (x.2 : U)).symm
    let πC := (IntertwiningMap.fst k ρC ρK).comp eu.symm.toIntertwiningMap
    have hπC (x : C₀) : πC (x : U) = x :=
      congrArg Prod.fst (C₀.prodEquivOfIsCompl_symm_apply_left K₀ hFit.symm x)
    have hMapC (x : C₀) : a x.val ∈ C₀ := by
      have hx : x.val ∈ LinearMap.range (a₀ ^ n) := by
        have hv : x.val ∈ LinearMap.range (a ^ n).toLinearMap := x.property
        rw [hPow] at hv
        exact hv
      obtain ⟨y, hy⟩ := hx
      change a₀ x.val ∈ LinearMap.range (a ^ n).toLinearMap
      rw [hPow, ← hStable]
      refine ⟨y, ?_⟩
      rw [pow_succ', mul_apply_eq_comp, hy]
    let aC : ρC.IntertwiningMap ρC :=
      { toLinearMap := (a₀.comp C₀.subtype).codRestrict C₀ hMapC
        isIntertwining' g := LinearMap.ext fun x =>
          Subtype.ext (DFunLike.congr_fun (a.isIntertwining' g) x.val) }
    have hSurj : Function.Surjective aC := by
      intro x
      have hx : x.val ∈ LinearMap.range (a₀ ^ (n + 1)) := by
        rw [hStable, ← hPow]
        exact x.property
      obtain ⟨y, hy⟩ := hx
      have hyC : (a₀ ^ n) y ∈ C₀ := by
        change (a₀ ^ n) y ∈ LinearMap.range (a ^ n).toLinearMap
        rw [hPow]
        exact LinearMap.mem_range_self _ _
      refine ⟨⟨(a₀ ^ n) y, hyC⟩, Subtype.ext ?_⟩
      change a₀ ((a₀ ^ n) y) = x.val
      simpa only [pow_succ', mul_apply_eq_comp] using hy
    let : Finite C₀ := Finite.of_injective Subtype.val Subtype.coe_injective
    let eC : ρC.Equiv ρC := aC.ofBijective hSurj.bijective_of_finite
    let jC := eu.toIntertwiningMap.comp (IntertwiningMap.inl k ρC ρK)
    let i := i₁.comp jC
    let r := eC.symm.toIntertwiningMap.comp (πC.comp r₁)
    have hr (x : C₀) : r (i x) = x := by
      have hix : jC x = (x : U) := add_zero _
      have h := hπC (aC x)
      change πC (a x.val) = aC x at h
      change eC.symm (πC (a (jC x))) = x
      rw [hix, h]
      exact eC.symm_apply_apply x
    let L := r.ker
    let L₀ := L.toSubmodule
    let f : C₀ × L₀ →ₗ[k] V := i.toLinearMap.coprod L₀.subtype
    have hf : Function.Bijective f := by
      constructor
      · intro x y h
        have hx : r x.2 = 0 := x.2.property
        have hy : r y.2 = 0 := y.2.property
        have hr' := congrArg r h
        change r (i x.1 + x.2) = r (i y.1 + y.2) at hr'
        simp only [map_add, hr, hx, hy, add_zero] at hr'
        refine Prod.ext hr' (Subtype.ext ?_)
        change i x.1 + x.2.val = i y.1 + y.2.val at h
        rw [hr'] at h
        exact add_left_cancel h
      · intro y
        have hy : y - i (r y) ∈ L₀ := by
          change r (y - i (r y)) = 0
          rw [map_sub, hr, sub_self]
        refine ⟨(r y, ⟨y - i (r y), hy⟩), ?_⟩
        change i (r y) + (y - i (r y)) = y
        rw [add_comm, sub_add_cancel]
    let ev : (ρC.prod L.toRepresentation).Equiv σ :=
      Representation.Equiv.mk (LinearEquiv.ofBijective f hf) fun g => LinearMap.ext fun x => by
        change i (ρC g x.1) + σ g x.2.val = σ g (i x.1 + x.2.val)
        rw [map_add]
        exact congrArg (· + σ g x.2.val) (DFunLike.congr_fun (i.isIntertwining' g) x.1)
    refine ⟨C, K, L, ⟨eu⟩, ⟨ev⟩, ?_⟩
    have hK : K₀ ≠ ⊤ := by
      intro h
      have hd := hFit.disjoint
      rw [h, top_disjoint] at hd
      exact hC hd
    by_contra! hn'
    apply hK
    apply top_unique
    intro x _
    by_contra hm
    exact (not_lt_of_ge hn') (Finite.card_subtype_lt hm)

end Representation
