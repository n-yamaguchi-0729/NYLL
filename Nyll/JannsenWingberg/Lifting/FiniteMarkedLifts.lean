/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.LiftingBound
public import Mathlib.GroupTheory.PGroup
public import Nyll.ProCGroups.Topologies.QuotientMaps

/-! # Finite lifts through a p-group kernel

Finiteness of continuous crossed homomorphisms with finite elementary abelian coefficients
implies finiteness of the marked lifts through a finite p-group kernel. An available power
bound on crossed homomorphisms gives the same bound on lifts. Both conclusions use the
induction that quotients by the elements of order dividing `p` in the center of the kernel.
-/

public section

noncomputable section

open CategoryTheory ContinuousCohomology ProCGroups
open scoped IsMulCommutative Topology

namespace JannsenWingberg

universe u

private def centralPTorsion (p : ℕ) (W : Type u) [Group W] : Subgroup W :=
  ((powMonoidHom p : Subgroup.center W →* Subgroup.center W).ker).map (Subgroup.center W).subtype

private theorem mem_centralPTorsion (p : ℕ) {W : Type u} [Group W] (x : W) :
    x ∈ centralPTorsion p W ↔ x ∈ Subgroup.center W ∧ x ^ p = 1 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property, congrArg Subtype.val (show y ^ p = 1 from hy)⟩
  · rintro ⟨hx, hpow⟩
    exact ⟨⟨x, hx⟩, Subtype.ext hpow, rfl⟩

private theorem centralPTorsion_characteristic (p : ℕ) (W : Type u) [Group W] :
    (centralPTorsion p W).Characteristic := by
  refine ⟨fun e => SetLike.ext fun x => ?_⟩
  change e x ∈ centralPTorsion p W ↔ x ∈ centralPTorsion p W
  have hcenter : (Subgroup.center W).Characteristic := inferInstance
  have hc : e x ∈ Subgroup.center W ↔ x ∈ Subgroup.center W :=
    SetLike.ext_iff.mp (hcenter.fixed e) x
  have he : (e x) ^ p = 1 ↔ x ^ p = 1 := by
    calc
      (e x) ^ p = 1 ↔ e (x ^ p) = e 1 := by rw [map_pow, map_one]
      _ ↔ x ^ p = 1 := e.injective.eq_iff
  rw [mem_centralPTorsion, mem_centralPTorsion, hc, he]

private theorem centralPTorsion_nontrivial (p : ℕ) [Fact p.Prime] (W : Type u) [Group W]
    [Finite W] [Nontrivial W] (hW : IsPGroup p W) : Nontrivial (centralPTorsion p W) := by
  have hCenter : Nontrivial (Subgroup.center W) := hW.center_nontrivial
  obtain ⟨z, hz⟩ := exists_ne (1 : Subgroup.center W)
  let y := z ^ (orderOf z / p)
  have hp : p.Prime := Fact.out
  have hy : orderOf y = p := orderOf_pow_orderOf_div (orderOf_pos z).ne'
    ((hW.to_subgroup (Subgroup.center W)).dvd_orderOf hz)
  have hy1 : y ≠ 1 := by
    intro he
    rw [he, orderOf_one] at hy
    exact hp.ne_one hy.symm
  have hyp : y ^ p = 1 := by rw [← hy, pow_orderOf_eq_one]
  let x : centralPTorsion p W :=
    ⟨y.val, (mem_centralPTorsion p y.val).mpr ⟨y.property, congrArg Subtype.val hyp⟩⟩
  exact ⟨⟨x, 1, fun he => hy1 (Subtype.ext
    (congrArg (fun w : centralPTorsion p W => (w : W)) he))⟩⟩

private theorem finite_card_le_of_fibers {A B : Type u} [Finite B] (f : A → B) (bound : ℕ)
    (h : ∀ y : B, Finite {x : A // f x = y} ∧ Nat.card {x : A // f x = y} ≤ bound) :
    Finite A ∧ Nat.card A ≤ Nat.card B * bound := by
  classical
  let e := Equiv.sigmaFiberEquiv f
  let : ∀ y : B, Finite {x : A // f x = y} := fun y => (h y).1
  let : Fintype B := Fintype.ofFinite B
  refine ⟨Finite.of_equiv _ e, ?_⟩
  rw [Nat.card_congr e.symm, Nat.card_sigma]
  calc
    ∑ y : B, Nat.card {x : A // f x = y} ≤ ∑ _ : B, bound :=
      Finset.sum_le_sum fun y _ => (h y).2
    _ = Nat.card B * bound := by rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul,
      Nat.card_eq_fintype_card]

variable {G D H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group D] [TopologicalSpace D]
  [Group H] [TopologicalSpace H] [DiscreteTopology H]

omit [IsTopologicalGroup G] [DiscreteTopology H] in
private theorem markedLift_apply_eq (ρ : H →ₜ* D) (marking : G →ₜ* D)
    (f : MarkedLift ρ marking) (a : G) : ρ (f.val a) = marking a :=
  DFunLike.congr_fun f.property a

private def liftProjection {Q : Type u} [Group Q] [TopologicalSpace Q]
    (π : H →ₜ* Q) (ρ : Q →ₜ* D) (marking : G →ₜ* D) :
    MarkedLift (ρ.comp π) marking → MarkedLift ρ marking :=
  fun f => ⟨π.comp f.val, f.property⟩

private def liftProjection_fiberEquiv {Q : Type u} [Group Q] [TopologicalSpace Q]
    (π : H →ₜ* Q) (ρ : Q →ₜ* D) (marking : G →ₜ* D) (e : MarkedLift ρ marking) :
    {f : MarkedLift (ρ.comp π) marking // liftProjection π ρ marking f =
      e} ≃ MarkedLift π e.val where
  toFun f := ⟨f.val.val, congrArg Subtype.val f.property⟩
  invFun f :=
    ⟨⟨f.val, by
      ext a
      change ρ (π (f.val a)) = marking a
      rw [markedLift_apply_eq π e.val f, markedLift_apply_eq ρ marking e]⟩,
      Subtype.ext f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [IsTopologicalGroup G] in
private theorem finite_markedLift_with_card_bound (p : ℕ) [Fact p.Prime]
    (hCrossed : ∀ (A : TopRep.{u} ℤ G) [Finite A] [DiscreteTopology A],
      Continuous (fun ga : G × A => A.ρ ga.1 ga.2) → (∀ a : A, p • a = 0) →
      Finite (CrossedHom A))
    [Finite H] (ρ : H →ₜ* D) (marking : G →ₜ* D) (hP : IsPGroup p ρ.toMonoidHom.ker) :
    Finite (MarkedLift ρ marking) ∧ ∀ exponent : ℕ,
      (∀ (A : TopRep.{u} ℤ G) [Finite A] [DiscreteTopology A],
        Continuous (fun ga : G × A => A.ρ ga.1 ga.2) → (∀ a : A, p • a = 0) →
        Nat.card (CrossedHom A) ≤ Nat.card A ^ exponent) →
      Nat.card (MarkedLift ρ marking) ≤ Nat.card ρ.toMonoidHom.ker ^ exponent := by
  classical
  induction hn : Nat.card ρ.toMonoidHom.ker using Nat.strong_induction_on generalizing H with
  | ind n ih =>
    let W := ρ.toMonoidHom.ker
    by_cases hW : Subsingleton W
    · have hker : ρ.toMonoidHom.ker = ⊥ := by
        apply le_antisymm _ bot_le
        intro x hx
        exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : W) 1)
      have hρ : Function.Injective ρ := ρ.toMonoidHom.ker_eq_bot_iff.mp hker
      have hS : Subsingleton (MarkedLift ρ marking) := ⟨fun f g => Subtype.ext (by
        ext a
        exact hρ ((markedLift_apply_eq ρ marking f a).trans
          (markedLift_apply_eq ρ marking g a).symm))⟩
      have h₁ : Nat.card (MarkedLift ρ marking) ≤ 1 := by
        have h := Nat.card_le_card_of_injective (fun _ : MarkedLift ρ marking => Unit.unit)
          (fun _ _ _ => Subsingleton.elim _ _)
        exact h.trans_eq Nat.card_unique
      have hpos : 0 < n := hn ▸ (Nat.card_pos (α := W))
      refine ⟨inferInstance, ?_⟩
      intro exponent _
      exact h₁.trans (Nat.succ_le_of_lt (pow_pos hpos exponent))
    have hW' : Nontrivial W := not_subsingleton_iff_nontrivial.mp hW
    let M₀ := centralPTorsion p W
    let M := M₀.map W.subtype
    have hChar : M₀.Characteristic := centralPTorsion_characteristic p W
    have hNormal : M.Normal := inferInstance
    have hNontrivial : Nontrivial M₀ := centralPTorsion_nontrivial p W hP
    let eM : M₀ ≃* M := Subgroup.equivMapOfInjective M₀ W.subtype Subtype.val_injective
    have hMcard : 1 < Nat.card M := by
      rw [← Nat.card_congr eM.toEquiv]
      exact Finite.one_lt_card
    have hMa : IsMulCommutative M₀ :=
      IsMulCommutative.of_setLike_mul_comm fun a ha b _ =>
        (Subgroup.mem_center_iff.mp ((mem_centralPTorsion p a).mp ha).1 b).symm
    have hMcomm : IsMulCommutative M := inferInstance
    have hMle : M ≤ W := by rintro _ ⟨x, _, rfl⟩; exact x.property
    have hMpow (x : M) : x.val ^ p = 1 := by
      obtain ⟨w, hw, hwx⟩ := x.property
      rw [← hwx]
      exact congrArg Subtype.val ((mem_centralPTorsion p w).mp hw).2
    have hQ : DiscreteTopology (H ⧸ M) := QuotientGroup.discreteTopology (isOpen_discrete _)
    let π : H →ₜ* H ⧸ M := ⟨QuotientGroup.mk' M, QuotientGroup.continuous_mk⟩
    let ρ₁ := QuotientGroup.liftₜ M ρ hMle
    have hcomp : ρ₁.comp π = ρ := rfl
    have hπker : π.toMonoidHom.ker = M := QuotientGroup.ker_mk' M
    have hW₁ : ρ₁.toMonoidHom.ker = W.map π.toMonoidHom := by
      ext z
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective M z
      constructor
      · intro ha
        exact ⟨a, ha, rfl⟩
      · rintro ⟨b, hb, hbz⟩
        change ρ₁ (QuotientGroup.mk' M a) = 1
        rw [← hbz]
        exact hb
    have hP₁ : IsPGroup p ρ₁.toMonoidHom.ker := by
      rw [hW₁]
      exact hP.map π.toMonoidHom
    let fW := (π.toMonoidHom.domRestrict W).rangeRestrict
    have hcardW : Nat.card M * Nat.card ρ₁.toMonoidHom.ker = Nat.card W := by
      have hkerW : fW.ker = M.subgroupOf W := by
        change (π.toMonoidHom.domRestrict W).rangeRestrict.ker = M.subgroupOf W
        rw [MonoidHom.ker_rangeRestrict, MonoidHom.ker_domRestrict, hπker]
      have hRange : (π.toMonoidHom.domRestrict W).range = W.map π.toMonoidHom := by
        change (π.toMonoidHom.comp W.subtype).range = W.map π.toMonoidHom
        rw [← MonoidHom.map_range, W.range_subtype]
      have he := Subgroup.card_ker_mul_card_of_surjective (f := fW)
        (π.toMonoidHom.domRestrict W).rangeRestrict_surjective
      rw [hkerW, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hMle).toEquiv,
        hRange, ← hW₁] at he
      exact he
    have hlt : Nat.card ρ₁.toMonoidHom.ker < n := by
      rw [← hn, ← hcardW]
      exact lt_mul_of_one_lt_left Nat.card_pos hMcard
    obtain ⟨hFin, hBound⟩ := ih _ hlt ρ₁ hP₁ rfl
    have hπcomm : IsMulCommutative π.toMonoidHom.ker := by
      rw [hπker]
      exact hMcomm
    have hFiber (e : MarkedLift ρ₁ marking) :
        Finite (MarkedLift π e.val) ∧ ∀ exponent : ℕ,
          (∀ (A : TopRep.{u} ℤ G) [Finite A] [DiscreteTopology A],
            Continuous (fun ga : G × A => A.ρ ga.1 ga.2) → (∀ a : A, p • a = 0) →
            Nat.card (CrossedHom A) ≤ Nat.card A ^ exponent) →
          Nat.card (MarkedLift π e.val) ≤ Nat.card M ^ exponent := by
      rcases isEmpty_or_nonempty (MarkedLift π e.val) with hempty | hnonempty
      · have hzero : Nat.card (MarkedLift π e.val) = 0 := Nat.card_eq_zero.mpr (Or.inl hempty)
        exact ⟨inferInstance, fun _ _ => hzero ▸ Nat.zero_le _⟩
      · let f₀ := Classical.choice hnonempty
        let A := liftingCoefficient π f₀.val
        have hA : Finite A := inferInstanceAs (Finite π.toMonoidHom.ker)
        have hA' : DiscreteTopology A := inferInstanceAs (DiscreteTopology π.toMonoidHom.ker)
        have hAp (a : A) : p • a = 0 := by
          apply Additive.toMul.injective
          apply Subtype.ext
          change ((a : Additive π.toMonoidHom.ker).toMul.val) ^ p = 1
          let x : π.toMonoidHom.ker := (a : Additive π.toMonoidHom.ker).toMul
          have hx : x.val ∈ M :=
            (congrArg (fun N : Subgroup H => x.val ∈ N) hπker).mp x.property
          exact hMpow ⟨x.val, hx⟩
        have hCont := liftingCoefficient_continuous π f₀.val
        have hFinA : Finite (CrossedHom A) := hCrossed A hCont hAp
        let eA := markedLiftEquivCrossedHom π e.val f₀
        refine ⟨Finite.of_equiv _ eA.symm, ?_⟩
        intro exponent hCount
        have hCountA := hCount A hCont hAp
        rw [Nat.card_congr eA]
        change Nat.card (CrossedHom A) ≤ Nat.card M ^ exponent
        have hCardA : Nat.card A = Nat.card M :=
          congrArg (fun N : Subgroup H => Nat.card N) hπker
        simpa only [hCardA] using hCountA
    let project := liftProjection π ρ₁ marking
    let : ∀ e : MarkedLift ρ₁ marking,
        Finite {f : MarkedLift (ρ₁.comp π) marking // project f = e} := fun e => by
        have : Finite (MarkedLift π e.val) := (hFiber e).1
        exact Finite.of_equiv _ (liftProjection_fiberEquiv π ρ₁ marking e).symm
    have hFinite : Finite (MarkedLift ρ marking) := by
      rw [← hcomp]
      exact Finite.of_equiv _ (Equiv.sigmaFiberEquiv project)
    refine ⟨hFinite, ?_⟩
    intro exponent hCount
    have hfib := finite_card_le_of_fibers project (Nat.card M ^ exponent)
      (fun e => by
        let ef := liftProjection_fiberEquiv π ρ₁ marking e
        exact ⟨inferInstance, (Nat.card_congr ef).le.trans ((hFiber e).2 exponent hCount)⟩)
    rw [hcomp] at hfib
    apply hfib.2.trans
    calc
      Nat.card (MarkedLift ρ₁ marking) * Nat.card M ^ exponent ≤
          Nat.card ρ₁.toMonoidHom.ker ^ exponent * Nat.card M ^ exponent :=
        Nat.mul_le_mul_right _ (hBound exponent hCount)
      _ = n ^ exponent := by rw [mul_comm, ← mul_pow, hcardW, ← hn]

omit [IsTopologicalGroup G] in
/-- Marked lifts through a finite `p`-group kernel form a finite set if continuous crossed
homomorphisms with finite elementary abelian coefficients form finite sets. -/
theorem finite_markedLift_of_finite_crossedHom (p : ℕ) [Fact p.Prime]
    (hCrossed : ∀ (A : TopRep.{u} ℤ G) [Finite A] [DiscreteTopology A],
      Continuous (fun ga : G × A => A.ρ ga.1 ga.2) → (∀ a : A, p • a = 0) →
      Finite (CrossedHom A))
    [Finite H] (ρ : H →ₜ* D) (marking : G →ₜ* D) (hP : IsPGroup p ρ.toMonoidHom.ker) :
    Finite (MarkedLift ρ marking) :=
  (finite_markedLift_with_card_bound p hCrossed ρ marking hP).1

omit [IsTopologicalGroup G] in
/-- Every finite `p`-group kernel has at most the same power of its order many lifts, provided
continuous crossed homomorphisms satisfy that bound for finite elementary abelian coefficients. -/
theorem finite_markedLift_and_card_le_of_crossedHom (p exponent : ℕ) [Fact p.Prime]
    (hCrossed : ∀ (A : TopRep.{u} ℤ G) [Finite A] [DiscreteTopology A],
      Continuous (fun ga : G × A => A.ρ ga.1 ga.2) → (∀ a : A, p • a = 0) →
      Finite (CrossedHom A) ∧ Nat.card (CrossedHom A) ≤ Nat.card A ^ exponent)
    [Finite H] (ρ : H →ₜ* D) (marking : G →ₜ* D) (hP : IsPGroup p ρ.toMonoidHom.ker) :
    Finite (MarkedLift ρ marking) ∧ Nat.card (MarkedLift ρ marking) ≤
      Nat.card ρ.toMonoidHom.ker ^ exponent := by
  have h := finite_markedLift_with_card_bound p
    (fun A _ _ hCont hAp => (hCrossed A hCont hAp).1) ρ marking hP
  exact ⟨h.1, h.2 exponent (fun A _ _ hCont hAp => (hCrossed A hCont hAp).2)⟩

end JannsenWingberg
