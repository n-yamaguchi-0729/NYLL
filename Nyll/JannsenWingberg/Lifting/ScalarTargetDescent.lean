/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.InitialLayerDescent
public import Nyll.JannsenWingberg.Lifting.ScalarTargetReduction

/-! # Descent to the second closed model layer -/

public section

namespace JannsenWingberg.LowerQCentral

open ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)
open scoped commutatorElement

private theorem term_two_eq_bot_of_commute_pow {W : Type*} [Group W] (p : ℕ)
    (hComm : ∀ x y : W, Commute x y) (hExponent : ∀ x : W, x ^ p ^ 2 = 1) :
    term (G := W) p 2 = ⊥ := by
  let f : W →* W :=
    { toFun := fun w => w ^ p
      map_one' := one_pow p
      map_mul' := fun x y => (hComm x y).mul_pow p }
  have hCommutator (A B : Subgroup W) : ⁅A, B⁆ ≤ ⊥ := by
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    exact Subgroup.mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr (hComm a b).eq)
  have hFirst : term (G := W) p 1 ≤ f.ker := by
    rw [term_succ]
    refine sup_le ?_ ((hCommutator _ _).trans bot_le)
    rw [relativePower_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, _, rfl⟩
    change (x ^ p) ^ p = 1
    rw [← pow_mul, ← pow_two, hExponent]
  apply le_antisymm _ bot_le
  rw [term_succ]
  refine sup_le ?_ (hCommutator _ _)
  rw [relativePower_eq_closure, Subgroup.closure_le]
  rintro _ ⟨x, hx, rfl⟩
  exact Subgroup.mem_bot.mpr (hFirst hx)

/-- A finite quotient whose marked kernel is abelian of exponent `p²` descends
from the actual second closed `p`-central term over that tame level. -/
theorem exists_ambientClosedTermDescent_to_scalar {G H : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [DiscreteTopology H] (p : ℕ)
    (D E : OpenNormalSubgroup G) (f : G →ₜ* H) (hf : Function.Surjective f)
    (W : Subgroup H) (hW : D.toSubgroup.map f.toMonoidHom = W)
    (hComm : ∀ x y : W, Commute x y) (hExponent : ∀ x : W, x ^ p ^ 2 = 1)
    (hE : (E : Subgroup G) = (term (G := D.toSubgroup) p 2).topologicalClosure.map
      D.toSubgroup.subtype) :
    ∃ g : G ⧸ (E : Subgroup G) →ₜ* H, Function.Surjective g ∧ g.comp (quotientProj E) = f := by
  let r : D.toSubgroup →* W :=
    (f.toMonoidHom.comp D.toSubgroup.subtype).codRestrict W
      (fun x => hW ▸ Subgroup.mem_map_of_mem f.toMonoidHom x.property)
  have hr : Function.Surjective r := by
    intro w
    obtain ⟨x, hx, he⟩ := show (w : H) ∈ D.toSubgroup.map f.toMonoidHom from hW.symm ▸ w.property
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  let k := f.toMonoidHom.comp D.toSubgroup.subtype
  have hmap : (term (G := D.toSubgroup) p 2).map k ≤ ⊥ := by
    change (term (G := D.toSubgroup) p 2).map (W.subtype.comp r) ≤ ⊥
    rw [← Subgroup.map_map, map_term_of_surjective p 2 r hr,
      term_two_eq_bot_of_commute_pow p hComm hExponent, Subgroup.map_bot]
  have hcont : Continuous k := f.continuous.comp continuous_subtypeVal
  have hclosed := Subgroup.map_topologicalClosure_le_of_map_le hcont hmap (isClosed_discrete _)
  have hker : (E : Subgroup G) ≤ f.toMonoidHom.ker := by
    rw [hE]
    rintro _ ⟨x, hx, rfl⟩
    exact Subgroup.mem_bot.mp (hclosed (Subgroup.mem_map_of_mem k hx))
  let : DiscreteTopology (G ⧸ (E : Subgroup G)) := QuotientGroup.discreteTopology E.isOpen
  let g : G ⧸ (E : Subgroup G) →ₜ* H :=
    ⟨QuotientGroup.lift (E : Subgroup G) f.toMonoidHom hker, continuous_of_discreteTopology⟩
  have hg (x : G) : g (quotientProj E x) = f x := rfl
  refine ⟨g, ?_, ContinuousMonoidHom.ext hg⟩
  intro y
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨quotientProj E x, hg x⟩

end JannsenWingberg.LowerQCentral

namespace JannsenWingberg.Model

open ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)

variable (p : ℕ) [Fact p.Prime]
variable {S Δ : Type*} [Group S] [Group Δ]

/-- The concrete scalar target is a quotient of the actual second-layer model stage. -/
theorem exists_modelScalarTarget_descent (h : ℤ_[p]ˣ)
    (q : S →* Δ) (β : Δ →* (ZMod (p ^ 2))ˣ)
    (eC : Multiplicative (ZMod (p ^ 2)) ≃* q.ker)
    [TopologicalSpace (ScalarRegularTarget p q β)] [DiscreteTopology (ScalarRegularTarget p q β)]
    (D E : OpenNormalSubgroup (Carrier p h))
    (Φ : Carrier p h →ₜ* ScalarRegularTarget p q β) (hΦ : Function.Surjective Φ)
    (hD : D.toSubgroup.map Φ.toMonoidHom = (scalarRegularTargetProjection p q β).ker)
    (hE : (E : Subgroup (Carrier p h)) =
      (LowerQCentral.term (G := D.toSubgroup) p 2).topologicalClosure.map D.toSubgroup.subtype) :
    ∃ g : Carrier p h ⧸ (E : Subgroup (Carrier p h)) →ₜ* ScalarRegularTarget p q β,
      Function.Surjective g ∧ g.comp (quotientProj E) = Φ := by
  obtain ⟨_, hComm, hExponent, _⟩ := scalarTargetReduction_properties p q β eC
  exact LowerQCentral.exists_ambientClosedTermDescent_to_scalar p D E Φ hΦ _ hD hComm hExponent hE

end JannsenWingberg.Model
