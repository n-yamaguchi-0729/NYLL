/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ProP.H2CentralExtensionClass
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Nyll.JannsenWingberg.Cohomology.IntegralCocycleSplitting
import Nyll.JannsenWingberg.Lifting.OpenSubgroupLifting
import Nyll.JannsenWingberg.Lifting.ProfiniteFiniteKernel

/-! # Degree-two vanishing from finite lifting -/

public section

namespace JannsenWingberg

open ClassFieldTower ClassFieldTower.ProP

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- The explicit central extension of a continuous degree-two class splits if the group
solves every finite lifting problem with p-group kernel. -/
theorem continuousH2_eq_zero_of_finite_pGroup_lifts (p : ℕ) [Fact p.Prime]
    (hG : ∀ {E H : Type u} [Group E] [Group H] [TopologicalSpace E] [TopologicalSpace H]
      [Finite E] [Finite H] [DiscreteTopology E] [DiscreteTopology H]
      (f : E →ₜ* H), Function.Surjective f → IsPGroup p f.toMonoidHom.ker →
      ∀ g : G →ₜ* H, ∃ s : G →ₜ* E, f.comp s = g)
    (x : Cohomology.continuousCohomologyZModPLifted p G 2) : x = 0 := by
  apply eq_zero_of_degreeTwoCentralExtension_section x
  let z := degreeTwoCocycleRepresentative x
  exact exists_profinite_lift_of_finite_pGroup_lifts p hG (H2CocycleExtension.projection z)
    (H2CocycleExtension.projection_surjective z) (H2CocycleExtension.kernel_isPGroup z)
    (ContinuousMonoidHom.id G)

/-- Degree-two vanishing also holds for every open subgroup of the original group. -/
theorem continuousH2_openSubgroup_eq_zero_of_finite_pGroup_lifts (p : ℕ) [Fact p.Prime]
    (hG : ∀ {E H : Type u} [Group E] [Group H] [TopologicalSpace E] [TopologicalSpace H]
      [Finite E] [Finite H] [DiscreteTopology E] [DiscreteTopology H]
      (f : E →ₜ* H), Function.Surjective f → IsPGroup p f.toMonoidHom.ker →
      ∀ g : G →ₜ* H, ∃ s : G →ₜ* E, f.comp s = g)
    (V : OpenSubgroup G)
    (x : Cohomology.continuousCohomologyZModPLifted p V.toSubgroup 2) : x = 0 := by
  let : CompactSpace V.toSubgroup := isCompact_iff_compactSpace.mp V.isClosed.isCompact
  apply continuousH2_eq_zero_of_finite_pGroup_lifts p ?_ x
  intro E H _ _ _ _ _ _ _ _ f hf hP g
  exact exists_finite_pGroup_lift_openSubgroup p V hG f hf hP g

/-- Finite p-kernel lifting kills degree-two cohomology with every p-power
cyclic coefficient. A representative is chosen from the actual cocycle quotient;
its central extension has a cyclic kernel of order `p ^ s`. -/
theorem continuousH2_primePower_eq_zero_of_finite_pGroup_lifts
    (p s : ℕ) [Fact p.Prime]
    (hG : ∀ {E H : Type u} [Group E] [Group H] [TopologicalSpace E] [TopologicalSpace H]
      [Finite E] [Finite H] [DiscreteTopology E] [DiscreteTopology H]
      (f : E →ₜ* H), Function.Surjective f → IsPGroup p f.toMonoidHom.ker →
      ∀ g : G →ₜ* H, ∃ t : G →ₜ* E, f.comp t = g)
    (x : Cohomology.continuousCohomologyZModPLifted (p ^ s) G 2) : x = 0 := by
  let : NeZero (p ^ s) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨z, rfl⟩ := PresentationH2Aux.homologyπ_surjective
    (Cohomology.trivialZModPLifted (p ^ s) G) 2 x
  apply (exists_integralCocycleSection_iff_class_eq_zero z).mp
  let : CompactSpace (H2CocycleExtension z) :=
    (H2CocycleExtension.toProdHomeomorph z).symm.compactSpace
  let : Finite (H2CocycleExtension.projection z).toMonoidHom.ker :=
    Finite.of_equiv (Multiplicative (FreeProPH2Cocycle.A (p ^ s)))
      (H2CocycleExtension.kernelMulEquiv z).symm.toEquiv
  have hCard : Nat.card (H2CocycleExtension.projection z).toMonoidHom.ker = p ^ s := by
    calc
      _ = Nat.card (Multiplicative (FreeProPH2Cocycle.A (p ^ s))) :=
        Nat.card_congr (H2CocycleExtension.kernelMulEquiv z).toEquiv
      _ = p ^ s := by
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_ulift, Nat.card_zmod]
  exact exists_profinite_lift_of_finite_pGroup_lifts p hG (H2CocycleExtension.projection z)
    (H2CocycleExtension.projection_surjective z) (IsPGroup.of_card (n := s) hCard)
    (ContinuousMonoidHom.id G)

/-- Every open subgroup has the same vanishing for the original p-power
coefficient, since finite p-kernel lifting passes to open subgroups. -/
theorem continuousH2_primePower_openSubgroup_eq_zero_of_finite_pGroup_lifts
    (p s : ℕ) [Fact p.Prime]
    (hG : ∀ {E H : Type u} [Group E] [Group H] [TopologicalSpace E] [TopologicalSpace H]
      [Finite E] [Finite H] [DiscreteTopology E] [DiscreteTopology H]
      (f : E →ₜ* H), Function.Surjective f → IsPGroup p f.toMonoidHom.ker →
      ∀ g : G →ₜ* H, ∃ t : G →ₜ* E, f.comp t = g)
    (V : OpenSubgroup G)
    (x : Cohomology.continuousCohomologyZModPLifted (p ^ s) V.toSubgroup 2) : x = 0 := by
  let : CompactSpace V.toSubgroup := isCompact_iff_compactSpace.mp V.isClosed.isCompact
  apply continuousH2_primePower_eq_zero_of_finite_pGroup_lifts p s ?_ x
  intro E H _ _ _ _ _ _ _ _ f hf hP g
  exact exists_finite_pGroup_lift_openSubgroup p V hG f hf hP g

end JannsenWingberg
