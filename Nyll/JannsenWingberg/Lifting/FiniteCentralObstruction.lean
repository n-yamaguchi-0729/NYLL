/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Tactic.Abel
public import Nyll.GaloisCohomology.ProP.FiniteTransgressionKernel
public import Nyll.GaloisCohomology.ProP.H2CocycleExtensionLiftDifference
public import Nyll.GaloisCohomology.ProP.H2CocycleExtensionPullback
public import Nyll.GaloisCohomology.ProP.PresentationQuotientEquiv
public import Nyll.JannsenWingberg.Lifting.FiniteCentralPushout

/-!
# The cohomological obstruction of a finite-stage kernel character

The transgression cocycle of the descended character realizes the finite central extension.
The actual ambient lift makes its inflated class vanish on the original group. A lift on the
original quotient, supplied by vanishing of the inflated class, extends the kernel character.
-/

@[expose] public section

noncomputable section

namespace JannsenWingberg.FiniteCentralPushout

open CategoryTheory ClassFieldTower.Cohomology ClassFieldTower.ProP
open ClassFieldTower.ProP.FreeProPH2Cocycle
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)

universe u

variable {p : ℕ} [Fact p.Prime]

section FactorSet

attribute [local instance] discreteQuotientTopology discreteQuotient

variable {B : Type u} [Group B] {N : Subgroup B} [N.Normal]
  (b : InvariantCharacter N (Multiplicative (ZMod p)))

private theorem normalizedCocycle_transgression (x y : B ⧸ N) :
    (normalizedCocycle (transgressionHomogeneousCocycle N b.hom b.conj_invariant) x y).down =
      transgressionFactor N b.hom x y - transgressionFactor N b.hom 1 1 := by
  let z := transgressionHomogeneousCocycle N b.hom b.conj_invariant
  change ((((trivialZModPCochainsLifted p (B ⧸ N)).iCycles 2).hom z).val 1 x (x * y)).down -
    ((((trivialZModPCochainsLifted p (B ⧸ N)).iCycles 2).hom z).val 1 1 1).down = _
  dsimp only [z]
  rw [iCycles_transgressionHomogeneousCocycle, transgressionHomogeneousCochain_apply,
    transgressionHomogeneousCochain_apply]
  simp only [inv_one, one_mul, inv_mul_cancel_left]

private theorem sectionResidue_mul_factor_one_one (n : N) :
    quotientSectionResidue N n.val * quotientSectionFactor N 1 1 = n := by
  apply Subtype.ext
  change n.val * (Quotient.out (QuotientGroup.mk' N n.val : B ⧸ N))⁻¹ *
    (Quotient.out (1 : B ⧸ N) * Quotient.out (1 : B ⧸ N) *
      (Quotient.out ((1 : B ⧸ N) * 1))⁻¹) = n.val
  have h : QuotientGroup.mk' N n.val = 1 := (QuotientGroup.eq_one_iff (N := N) n.val).2 n.property
  rw [h, one_mul, mul_inv_cancel_right, inv_mul_cancel_right]

variable [TopologicalSpace B] [DiscreteTopology B]

/-- The ambient map to the existing normalized cocycle extension, retaining the original
quotient and realizing the descended character on its kernel. -/
theorem exists_transgression_ambient_lift :
    let z := transgressionHomogeneousCocycle N b.hom b.conj_invariant
    ∃ a : B →ₜ* H2CocycleExtension z,
      (∀ g : B, (a g).right = QuotientGroup.mk' N g) ∧
        ∀ n : N, (a n.val).left.down = (b.hom n).toAdd := by
  let z := transgressionHomogeneousCocycle N b.hom b.conj_invariant
  let k := transgressionFactor N b.hom 1 1
  let a : B →ₜ* H2CocycleExtension z :=
    { toFun := fun g => ⟨ULift.up ((b.hom (quotientSectionResidue N g)).toAdd + k),
        QuotientGroup.mk' N g⟩
      map_one' := by
        apply H2CocycleExtension.ext
        · apply ULift.ext
          change (b.hom (quotientSectionResidue N 1)).toAdd + k = 0
          have h := congrArg (fun r : N => (b.hom r).toAdd)
            (sectionResidue_mul_factor_one_one (1 : N))
          change (b.hom (quotientSectionResidue N 1 * quotientSectionFactor N 1 1)).toAdd =
            (b.hom 1).toAdd at h
          rw [map_mul, toAdd_mul, map_one] at h
          exact h
        · exact map_one (QuotientGroup.mk' N)
      map_mul' := fun g h => by
        apply H2CocycleExtension.ext
        · apply ULift.ext
          change (b.hom (quotientSectionResidue N (g * h))).toAdd + k =
            ((b.hom (quotientSectionResidue N g)).toAdd + k) +
              ((b.hom (quotientSectionResidue N h)).toAdd + k) +
              (normalizedCocycle z (QuotientGroup.mk' N g) (QuotientGroup.mk' N h)).down
          rw [character_quotientSectionResidue_mul N b.hom b.conj_invariant,
            normalizedCocycle_transgression b]
          change _ = _ + (transgressionFactor N b.hom (QuotientGroup.mk' N g)
            (QuotientGroup.mk' N h) - k)
          abel
        · exact map_mul (QuotientGroup.mk' N) g h
      continuous_toFun := continuous_of_discreteTopology }
  refine ⟨a, fun _ => rfl, ?_⟩
  intro n
  change (b.hom (quotientSectionResidue N n.val)).toAdd + k = (b.hom n).toAdd
  have h := congrArg (fun r : N => (b.hom r).toAdd) (sectionResidue_mul_factor_one_one n)
  rw [map_mul, toAdd_mul] at h
  exact h

end FactorSet

section Obstruction

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]

/-- The invariant closed-kernel character has an explicit obstruction class in the quotient.
It pulls back to zero on the ambient group, and its vanishing extends the character. -/
theorem exists_kernel_character_obstruction (R : ClosedSubgroup H) [R.Normal]
    (χ : R →ₜ* Multiplicative (ZMod p))
    (hχ : ∀ g : H, ∀ n : R, χ (MulAut.conjNormal g n) = χ n) :
    ∃ β : continuousCohomologyZModPLifted p (H ⧸ (R : Subgroup H)) 2,
      (continuousCohomologyZModPMapLifted p
        (ProCGroups.ContinuousMonoidHom.quotientMk (R : Subgroup H)) 2).hom β = 0 ∧
      (β = 0 → ∃ η : H →ₜ* Multiplicative (ZMod p), ∀ n : R, η n.val = χ n) := by
  obtain ⟨U, b, hb⟩ := exists_finite_stage R χ hχ
  let B := H ⧸ (U : Subgroup H)
  let N := quotientImage (R : Subgroup H) U
  let F := B ⧸ N
  let : TopologicalSpace F := discreteQuotientTopology N
  have : DiscreteTopology F := discreteQuotient N
  let z := transgressionHomogeneousCocycle N b.hom b.conj_invariant
  let q : (H ⧸ (R : Subgroup H)) →ₜ* F :=
    { toMonoidHom := QuotientGroup.map (R : Subgroup H) N (quotientProj U).toMonoidHom
        (by
          intro g hg
          exact ⟨g, hg, rfl⟩)
      continuous_toFun := by
        apply Continuous.quotient_lift
        exact (show Continuous (QuotientGroup.mk' N : B → F) from
          continuous_of_discreteTopology).comp (quotientProj U).continuous_toFun }
  let j := ProCGroups.ContinuousMonoidHom.quotientMk (R : Subgroup H)
  obtain ⟨a, ha, haN⟩ := exists_transgression_ambient_lift b
  let s := a.comp (quotientProj U)
  have hs : (H2CocycleExtension.projection z).comp s = q.comp j := by
    apply ContinuousMonoidHom.ext
    intro g
    change (a (quotientProj U g)).right = QuotientGroup.mk' N (quotientProj U g)
    exact ha (quotientProj U g)
  let zclass := ContinuousCohomology.π (trivialZModPLifted p F) 2 z
  let β := (continuousCohomologyZModPMapLifted p q 2).hom zclass
  refine ⟨β, ?_, ?_⟩
  · have hcomp := ConcreteCategory.congr_hom
      (continuousCohomologyZModPMapLifted_comp p q j 2) zclass
    change _ = (continuousCohomologyZModPMapLifted p j 2).hom β at hcomp
    exact hcomp.symm.trans (H2CocycleExtension.restriction_eq_zero_of_lift (q.comp j) z s hs)
  · intro hβ
    obtain ⟨t, ht⟩ := H2CocycleExtension.exists_lift_of_restriction_eq_zero q z hβ
    have hsame : (H2CocycleExtension.projection z).comp s =
        (H2CocycleExtension.projection z).comp (t.comp j) := by
      apply ContinuousMonoidHom.ext
      intro g
      exact (DFunLike.congr_fun hs g).trans (DFunLike.congr_fun ht (j g)).symm
    refine ⟨H2CocycleExtension.liftDifference z s (t.comp j) hsame, ?_⟩
    intro n
    have hn : j n.val = 1 := (QuotientGroup.eq_one_iff (N := (R : Subgroup H)) n.val).2 n.property
    rw [H2CocycleExtension.liftDifference_apply]
    change Multiplicative.ofAdd ((a (quotientProj U n.val)).left.down -
      (t (j n.val)).left.down) = χ n
    rw [hn, map_one]
    change Multiplicative.ofAdd ((a (quotientProj U n.val)).left.down - 0) = χ n
    rw [sub_zero, ← show (quotientImageHom (R : Subgroup H) U n).val =
      quotientProj U n.val from rfl,
      haN]
    exact DFunLike.congr_fun hb n

/-- Injective pullback in degree two extends every invariant character of the actual kernel
of a continuous surjection. -/
theorem exists_extension_of_injective_H2 {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (f : H →ₜ* G) (hf : Function.Surjective f)
    (hH2 : Function.Injective (continuousCohomologyZModPMapLifted p f 2).hom)
    (χ : f.toMonoidHom.ker →ₜ* Multiplicative (ZMod p))
    (hχ : ∀ g : H, ∀ n : f.toMonoidHom.ker, χ (MulAut.conjNormal g n) = χ n) :
    ∃ η : H →ₜ* Multiplicative (ZMod p), ∀ n : f.toMonoidHom.ker, η n.val = χ n := by
  let R : ClosedSubgroup H := ⟨f.toMonoidHom.ker, ProCGroups.ContinuousMonoidHom.isClosed_ker f⟩
  have : R.Normal := inferInstanceAs f.toMonoidHom.ker.Normal
  obtain ⟨β, hβ, hExt⟩ := exists_kernel_character_obstruction R χ hχ
  let j := ProCGroups.ContinuousMonoidHom.quotientMk (R : Subgroup H)
  let e₀ := QuotientGroup.quotientKerEquivOfSurjective f.toMonoidHom hf
  have he_cont : Continuous e₀ := by
    apply Continuous.quotient_lift
    exact f.continuous_toFun
  let e := ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2
    e₀.toMonoidHom he_cont e₀.bijective
  let r : G →ₜ* H ⧸ (R : Subgroup H) := e.symm.toContinuousMonoidHom
  have hr : r.comp f = j := by
    apply ContinuousMonoidHom.ext
    intro g
    exact e.symm_apply_apply (j g)
  let eH2 := continuousCohomologyZModPLiftedLinearEquiv (p := p) e.symm 2
  apply hExt
  apply eH2.injective
  apply hH2
  rw [map_zero, map_zero]
  have hcomp := continuousCohomologyZModPMapLifted_comp p r f 2
  rw [hr] at hcomp
  exact (ConcreteCategory.congr_hom hcomp β).symm.trans hβ

end Obstruction

end JannsenWingberg.FiniteCentralPushout

end
