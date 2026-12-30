/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Tactic.Abel
public import Nyll.GaloisCohomology.Topology.ContinuousH1CoprimeNormalImage
public import Nyll.GaloisCohomology.Topology.InvariantCoefficientSubrepresentation
public import Nyll.JannsenWingberg.Tame.ProcyclicCrossedHom
public import Nyll.JannsenWingberg.Tame.TameInertia

/-! # Counting finite tame crossed homomorphisms -/

public section

namespace JannsenWingberg.TamePresentation

open ClassFormation ContRepresentation ContinuousCohomology TopRep

private theorem crossedHom_ext {G : Type*} [Group G] [TopologicalSpace G]
    {A : TopRep ℤ G} {c d : CrossedHom A} (h : ∀ g, c.toFun g = d.toFun g) : c = d := by
  cases c
  cases d
  congr 1
  exact funext h

variable (q : ℕ) (A : TopRep ℤ (Carrier q))

local notation "I" => inertiaSubgroup q
local notation "s" => frobeniusSection q
local notation "d" => degree q

private def principalRestriction : A →+ (I → A) where
  toFun a i := A.ρ i.val a - a
  map_zero' := funext fun i => by
    change A.ρ i.val 0 - 0 = 0
    rw [map_zero, sub_zero]
  map_add' a b := funext fun i => by
    change A.ρ i.val (a + b) - (a + b) = (A.ρ i.val a - a) + (A.ρ i.val b - b)
    rw [map_add]
    abel

private abbrev NormalizedCrossedHom := {c : CrossedHom A // ∀ i : I, c.toFun i.val = 0}

variable (hA : Continuous (fun ga : Carrier q × A => A.ρ ga.1 ga.2))

private def shiftCrossedHom (c : CrossedHom A) (b : A) : CrossedHom A where
  toFun g := c.toFun g + (A.ρ g b - b)
  continuous_toFun := c.continuous_toFun.add
    ((hA.comp (continuous_id.prodMk continuous_const)).sub continuous_const)
  map_mul g h := by
    have hm : A.ρ (g * h) b = A.ρ g (A.ρ h b) := DFunLike.congr_fun (map_mul A.ρ g h) b
    rw [c.map_mul, hm, map_add, map_sub]
    abel

section Finite

variable [Finite A] [DiscreteTopology A]
variable (p : ℕ) [Fact p.Prime] (hpq : p ∣ q) (hpA : ∀ a : A, p • a = 0)

include hA hpq hpA in
private theorem exists_primitive_on_inertia (c : CrossedHom A) :
    ∃ b : A, ∀ i : I, c.toFun i.val = A.ρ i.val b - b := by
  apply crossedHom_primitive_on_coprimeAffineImage A I p hpA c
  let D := Equiv.Perm A
  let : TopologicalSpace D := ⊥
  let : DiscreteTopology D := discreteTopology_bot _
  let f : Carrier q →ₜ* D :=
    ⟨crossedAffinePerm A c, (crossedAffinePerm_locallyConstant A hA c).continuous⟩
  change ¬ p ∣ Nat.card ((f.toMonoidHom.comp (inertiaSubgroup q).subtype).range)
  rw [MonoidHom.range_comp, Subgroup.range_subtype, map_inertiaSubgroup_eq_zpowers q f,
    Nat.card_zpowers]
  have hOrder := orderOf_map_coprime_of_tame_relation f.toMonoidHom (relation q)
  exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp (hOrder.of_dvd_right hpq).symm

private noncomputable def crossedHomEquivInertiaRange :
    CrossedHom A ≃ (principalRestriction q A).range × NormalizedCrossedHom q A := by
  let δ := principalRestriction q A
  let restriction (c : CrossedHom A) : δ.range :=
    ⟨fun i => c.toFun i.val, by
      obtain ⟨b, hb⟩ := exists_primitive_on_inertia q A hA p hpq hpA c
      exact ⟨b, funext fun i => (hb i).symm⟩⟩
  let preimage := δ.rangeRestrict_surjective.hasRightInverse.choose
  have hPreimage := δ.rangeRestrict_surjective.hasRightInverse.choose_spec
  have hPrincipal (a : δ.range) (i : I) : A.ρ i.val (preimage a) - preimage a = a.val i :=
    congrFun (congrArg Subtype.val (hPreimage a)) i
  let shift := shiftCrossedHom q A hA
  let normalize (c : CrossedHom A) : NormalizedCrossedHom q A :=
    ⟨shift c (-preimage (restriction c)), fun i => by
      change c.toFun i.val +
        (A.ρ i.val (-preimage (restriction c)) - -preimage (restriction c)) = 0
      have h := hPrincipal (restriction c) i
      change A.ρ i.val (preimage (restriction c)) - preimage (restriction c) = c.toFun i.val at h
      rw [map_neg, ← h]
      abel⟩
  have hRestrict (a : δ.range) (c : NormalizedCrossedHom q A) :
      restriction (shift c.val (preimage a)) = a := by
    apply Subtype.ext
    funext i
    change c.val.toFun i.val + (A.ρ i.val (preimage a) - preimage a) = a.val i
    rw [c.property i, zero_add, hPrincipal]
  refine
    { toFun := fun c => (restriction c, normalize c)
      invFun := fun ac => shift ac.2.val (preimage ac.1)
      left_inv := ?_
      right_inv := ?_ }
  · intro c
    apply crossedHom_ext
    intro g
    change c.toFun g + (A.ρ g (-preimage (restriction c)) - -preimage (restriction c)) +
      (A.ρ g (preimage (restriction c)) - preimage (restriction c)) = c.toFun g
    rw [map_neg]
    abel
  · rintro ⟨a, c⟩
    apply Prod.ext
    · exact hRestrict a c
    · apply Subtype.ext
      apply crossedHom_ext
      intro g
      change c.val.toFun g + (A.ρ g (preimage a) - preimage a) +
        (A.ρ g (-preimage (restriction (shift c.val (preimage a)))) -
          -preimage (restriction (shift c.val (preimage a)))) = c.val.toFun g
      rw [hRestrict, map_neg]
      abel

end Finite

private theorem action_mul (g h : Carrier q) (b : A) :
    A.ρ (g * h) b = A.ρ g (A.ρ h b) := DFunLike.congr_fun (map_mul A.ρ g h) b

private def conjugateBack (g : Carrier q) (i : I) : I := MulAut.conjNormal g⁻¹ i

private theorem mul_conjugateBack (g : Carrier q) (i : I) :
    (i : Carrier q) * g = g * (conjugateBack q g i : Carrier q) := by
  change (i : Carrier q) * g = g * (g⁻¹ * (i : Carrier q) * g⁻¹⁻¹)
  rw [inv_inv, mul_assoc, mul_inv_cancel_left]

private theorem section_value_invariant (c : NormalizedCrossedHom q A) (t : ZHatMul) (i : I) :
    A.ρ i.val (c.val.toFun (s t)) = c.val.toFun (s t) := by
  have hLeft := c.val.map_mul i.val (s t)
  have hRight := c.val.map_mul (s t) (conjugateBack q (s t) i).val
  rw [c.property i, zero_add, mul_conjugateBack] at hLeft
  rw [c.property, map_zero, add_zero] at hRight
  exact hLeft.symm.trans hRight

variable [Finite A] [DiscreteTopology A]

include hA in
private theorem card_normalizedCrossedHom :
    Nat.card (NormalizedCrossedHom q A) = Nat.card (principalRestriction q A).ker := by
  let : Module ℤ A := A.hV2
  let δ := principalRestriction q A
  let V : Submodule ℤ A := (TopRep.res (inertiaSubgroup q).subtype A).ρ.invariants
  have hV (a : A) : a ∈ V ↔ ∀ i : I, A.ρ i.val a = a := Iff.rfl
  have hKer : V.toAddSubgroup = δ.ker := by
    ext a
    change a ∈ V ↔ δ a = 0
    rw [hV]
    constructor
    · intro ha
      exact funext fun i => sub_eq_zero.mpr (ha i)
    · intro ha i
      exact sub_eq_zero.mp (congrFun ha i)
  let B := TopRep.res (frobeniusSection q).toMonoidHom A
  have hStable (t : ZHatMul) : V ≤ V.comap (B.ρ t).toLinearMap := by
    intro a ha
    apply (hV _).mpr
    intro i
    change A.ρ i.val (A.ρ (s t) a) = A.ρ (s t) a
    rw [← action_mul, mul_conjugateBack, action_mul, (hV a).mp ha]
  let C := invariantSubmoduleTopRep ℤ ZHatMul B V hStable
  let : Finite C := inferInstanceAs (Finite V)
  let : DiscreteTopology B := inferInstanceAs (DiscreteTopology A)
  let : DiscreteTopology C := invariantSubmoduleTopRep_discrete ℤ ZHatMul B V hStable
  have hB : Continuous (fun ga : ZHatMul × B => B.ρ ga.1 ga.2) :=
    hA.comp (((frobeniusSection q).continuous_toFun.comp continuous_fst).prodMk continuous_snd)
  have hC := invariantSubmoduleTopRep_action_continuous ℤ ZHatMul B V hStable hB
  let n (g : Carrier q) : I := ⟨g * (s (d g))⁻¹, by
    rw [← degree_kernel_eq_inertiaSubgroup q]
    apply MonoidHom.mem_ker.mpr
    change d (g * (s (d g))⁻¹) = 1
    rw [map_mul, map_inv, degree_frobeniusSection, mul_inv_cancel]⟩
  have hn (g : Carrier q) : (n g : Carrier q) * s (d g) = g := inv_mul_cancel_right g _
  have hAction (g : Carrier q) (a : V) : A.ρ g a.val = A.ρ (s (d g)) a.val := by
    calc
      A.ρ g a.val = A.ρ ((n g : Carrier q) * s (d g)) a.val :=
        congrArg (fun x => A.ρ x a.val) (hn g).symm
      _ = A.ρ (n g).val (A.ρ (s (d g)) a.val) := action_mul q A _ _ _
      _ = A.ρ (s (d g)) a.val := (hV _).mp (hStable (d g) a.property) (n g)
  let restrict (c : NormalizedCrossedHom q A) : CrossedHom C :=
    { toFun := fun t => ⟨c.val.toFun (s t), (hV _).mpr (section_value_invariant q A c t)⟩
      continuous_toFun := (c.val.continuous_toFun.comp (frobeniusSection q).continuous_toFun)
        |>.subtype_mk _
      map_mul := fun t u => by
        apply Subtype.ext
        change c.val.toFun (s (t * u)) = c.val.toFun (s t) + A.ρ (s t) (c.val.toFun (s u))
        rw [map_mul, c.val.map_mul] }
  let extend (c : CrossedHom C) : NormalizedCrossedHom q A :=
    ⟨{ toFun := fun g => (c.toFun (d g) : V).val
       continuous_toFun := continuous_subtypeVal.comp
         (c.continuous_toFun.comp (degree q).continuous_toFun)
       map_mul := fun g h => by
         have hf := congrArg (fun a : C => (a : V).val) (c.map_mul (d g) (d h))
         change (c.toFun (d g * d h) : V).val =
           (c.toFun (d g) : V).val + A.ρ (s (d g)) (c.toFun (d h) : V).val at hf
         change (c.toFun (d (g * h)) : V).val =
           (c.toFun (d g) : V).val + A.ρ g (c.toFun (d h) : V).val
         rw [map_mul (degree q)]
         exact hf.trans (congrArg ((c.toFun (d g) : V).val + ·)
           (hAction g (show V from c.toFun (d h))).symm) }, fun i => by
       have hm : i.val ∈ (degree q).toMonoidHom.ker := by
         rw [degree_kernel_eq_inertiaSubgroup]
         exact i.property
       have hi : d i.val = 1 := MonoidHom.mem_ker.mp hm
       change (c.toFun (d i.val) : V).val = 0
       rw [hi, c.map_one]
       rfl⟩
  let e : NormalizedCrossedHom q A ≃ CrossedHom C :=
    { toFun := restrict
      invFun := extend
      left_inv := fun c => by
        apply Subtype.ext
        apply crossedHom_ext
        intro g
        change c.val.toFun (s (d g)) = c.val.toFun g
        have h := c.val.map_mul (n g : Carrier q) (s (d g))
        rw [hn, c.property (n g), zero_add, section_value_invariant] at h
        exact h.symm
      right_inv := fun c => by
        apply crossedHom_ext
        intro t
        apply Subtype.ext
        change (c.toFun (d (s t)) : V).val = (c.toFun t : V).val
        rw [degree_frobeniusSection] }
  calc
    Nat.card (NormalizedCrossedHom q A) = Nat.card (CrossedHom C) := Nat.card_congr e
    _ = Nat.card V := card_zHatCrossedHom C hC
    _ = Nat.card δ.ker := by
      change Nat.card V.toAddSubgroup = Nat.card δ.ker
      rw [hKer]

/-- The set of continuous crossed homomorphisms of the tame group with finite discrete
mod-`p` coefficients has the same cardinality as the coefficient group. -/
theorem card_tameCrossedHom (p q : ℕ) [Fact p.Prime] (hpq : p ∣ q)
    (A : TopRep ℤ (Carrier q)) [Finite A] [DiscreteTopology A]
    (hA : Continuous (fun ga : Carrier q × A => A.ρ ga.1 ga.2)) (hpA : ∀ a : A, p • a = 0) :
    Nat.card (CrossedHom A) = Nat.card A := by
  let δ := principalRestriction q A
  calc
    Nat.card (CrossedHom A) = Nat.card (δ.range × NormalizedCrossedHom q A) :=
      Nat.card_congr (crossedHomEquivInertiaRange q A hA p hpq hpA)
    _ = Nat.card δ.range * Nat.card δ.ker := by
      rw [Nat.card_prod, card_normalizedCrossedHom q A hA]
    _ = Nat.card A := by rw [Nat.mul_comm, AddSubgroup.card_ker_mul_card_range]

end JannsenWingberg.TamePresentation
