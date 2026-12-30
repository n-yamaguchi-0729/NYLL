/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.H2Trace
public import Nyll.JannsenWingberg.Cohomology.ModelH2Bound
public import Nyll.JannsenWingberg.Cohomology.ModelRelatorRestrictionTrace

/-! # The exact degree-two trace on a finite tame stage -/

public section

local instance {H T : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group T] [TopologicalSpace T] (π : H →ₜ* T) (J : OpenNormalSubgroup T) :
    IsTopologicalGroup (JannsenWingberg.markedPreimage π J) :=
  inferInstanceAs (IsTopologicalGroup (↥(JannsenWingberg.markedPreimage π J : Subgroup H)))

namespace JannsenWingberg.Model

open ClassFieldTower.Cohomology ClassFieldTower.ProP
open ClassFieldTower.ProP.FreeProPH2Cocycle
open ProCGroups ProCGroups.ProC ProCGroups.Presentations
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_eq_one_iff)

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime]

local notation "T" => TamePresentation.Carrier p

/-- On an open tame preimage, the weighted relator trace defines an injective map on
continuous degree-two cohomology. Its value can be computed from any cocycle lift. -/
theorem exists_injective_modelH2Trace_on_tamePreimage (hp : 2 < p) (h : ℤ_[p]ˣ)
    (J : OpenNormalSubgroup T) [Fintype (T ⧸ (J : Subgroup T))]
    (s : T ⧸ (J : Subgroup T) → T) (hs : Function.RightInverse s (quotientProj J))
    (χ : T ⧸ (J : Subgroup T) →* ℤ_[p]ˣ)
    (hχσ : χ (quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1) :
    let f := fromRelativeFree p h
    let π := tameProjection p h
    let πF := π.comp f
    let U := markedPreimage πF J
    let X := markedPreimage π J
    let j : U →ₜ* X := markedRestriction (πE := πF) (πG := π) f rfl J
    let i := relatorKernelEvaluation p h J s
    let χR := (Units.map PadicInt.toZMod.toMonoidHom).comp χ
    let w := modelCharacterTrace χR
    ∃ tr : continuousCohomologyZModPLifted p X 2 →ₗ[ZMod p] ZMod p,
      Function.Injective tr ∧
      ∀ (z : trivialZModPCocyclesLifted p X 2) (l : U →ₜ* H2CocycleExtension z)
        (hl : (H2CocycleExtension.projection z).comp l = j),
        tr (ContinuousCohomology.π (trivialZModPLifted p X) 2 z) =
          w (i (invariantKernelCharacterOfLift j z l hl)) := by
  intro f π πF U X j i χR w
  have hj : Function.Surjective j :=
    markedRestriction_surjective f (fromRelativeFree_surjective p h) rfl J
  let : CompactSpace U := isCompact_iff_compactSpace.mp U.toOpenSubgroup.isClosed.isCompact
  let : CompactSpace X := isCompact_iff_compactSpace.mp X.toOpenSubgroup.isClosed.isCompact
  let : T2Space U := inferInstanceAs (T2Space (↥(U : Subgroup (RelativeFree p))))
  let : T2Space X := inferInstanceAs (T2Space (↥(X : Subgroup (Carrier p h))))
  have hU (x : continuousCohomologyZModPLifted p U 2) : x = 0 :=
    continuousH2_relativeFree_openSubgroup_eq_zero p U.toOpenSubgroup x
  have hi : Function.Injective i := relatorKernelEvaluation_injective p h J s hs
  let r := invariantKernelCharacterRestriction p j.toMonoidHom.ker
  have hr : LinearMap.ker w ≤ LinearMap.range (i.comp r) :=
    ker_trace_le_range_relatorKernelEvaluation_restriction p h J s hs χ hχσ hχτ hh
  have hUpper : LinearMap.range (i.comp r) ≤ LinearMap.ker w :=
    range_relatorKernelEvaluation_restriction_le_ker_trace p hp h J s hs χ hχσ hχτ hh
  exact exists_injective_h2Trace_of_exact_restriction j hj hU i w hi (le_antisymm hUpper hr)

end JannsenWingberg.Model

namespace JannsenWingberg.FiniteExtensionModel

open ClassFieldTower.Cohomology ClassFieldTower.ProP
open ClassFieldTower.ProP.FreeProPH2Cocycle
open ProCGroups ProCGroups.ProC ProCGroups.Presentations
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_eq_one_iff)

attribute [local instance] continuousH1ZModModule

/-- The original full relator defines a faithful integral degree-two trace on
each marked tame stage. Its value is computed using that same relator and any
actual cocycle lift through the relative-free presentation. -/
theorem exists_injective_modelH2_primePower_trace_on_tamePreimage
    (p : ℕ) [Fact p.Prime] (hp : 2 < p) (f n depth k : ℕ) (hf : 0 < f)
    (hkd : k ≤ depth) (g : ℤ_[p]ˣ)
    (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
    (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f)))
    [Fintype (TamePresentation.Carrier (p ^ f) ⧸
      (J : Subgroup (TamePresentation.Carrier (p ^ f))))]
    (reps : (TamePresentation.Carrier (p ^ f) ⧸
      (J : Subgroup (TamePresentation.Carrier (p ^ f)))) → TamePresentation.Carrier (p ^ f))
    (hReps : Function.RightInverse reps (quotientProj J))
    (χ : (TamePresentation.Carrier (p ^ f) ⧸
      (J : Subgroup (TamePresentation.Carrier (p ^ f)))) →* (ZMod (p ^ k))ˣ)
    (hχσ : (χ (quotientProj J (TamePresentation.sigma (p ^ f))) : ZMod (p ^ k)) =
      PadicInt.toZModPow k (g : ℤ_[p]))
    (hχτ : χ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZModPow k
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) : ZMod (p ^ k)) ^ j) :
    let q := fromRelativeFree p f n depth g β a b
    let π := tameProjection p f n depth g β a b hf
    let πF := π.comp q
    let U := markedPreimage πF J
    let X := markedPreimage π J
    let qJ : U →ₜ* X := markedRestriction (πE := πF) (πG := π) q rfl J
    let i := relatorKernelEvaluation p f n depth hf g β a b J (p ^ k) reps
    let w := modelCharacterTrace χ
    ∃ tr : continuousCohomologyZModPLifted (p ^ k) X 2 →ₗ[ZMod (p ^ k)] ZMod (p ^ k),
      Function.Injective tr ∧
      ∀ (z : trivialZModPCocyclesLifted (p ^ k) X 2) (l : U →ₜ* H2CocycleExtension z)
        (hl : (H2CocycleExtension.projection z).comp l = qJ),
        tr (ContinuousCohomology.π (trivialZModPLifted (p ^ k) X) 2 z) =
          w (i (invariantKernelCharacterOfLift qJ z l hl)) := by
  intro q π πF U X qJ i w
  have hqJ : Function.Surjective qJ :=
    markedRestriction_surjective q (fromRelativeFree_surjective p f n depth g β a b) rfl J
  let : CompactSpace U := isCompact_iff_compactSpace.mp U.toOpenSubgroup.isClosed.isCompact
  let : CompactSpace X := isCompact_iff_compactSpace.mp X.toOpenSubgroup.isClosed.isCompact
  let : T2Space U := inferInstanceAs (T2Space (↥(U : Subgroup (RelativeFree p f n))))
  let : T2Space X := inferInstanceAs (T2Space (↥(X : Subgroup (Carrier p f n depth g β a b))))
  have hU (x : continuousCohomologyZModPLifted (p ^ k) U 2) : x = 0 :=
    continuousH2_primePower_relativeFree_openSubgroup_eq_zero p f n k hf U.toOpenSubgroup x
  have hi : Function.Injective i :=
    relatorKernelEvaluation_injective p f n depth hf g β a b J (p ^ k) reps hReps
  let r := invariantKernelCharacterRestriction (p ^ k) qJ.toMonoidHom.ker
  have hr : LinearMap.ker w ≤ LinearMap.range (i.comp r) :=
    ker_trace_le_range_relatorKernelEvaluation_primePower_restriction
      p hp f n depth k hf g β a b J reps hReps χ hχσ hχτ hβ
  have hUpper : LinearMap.range (i.comp r) ≤ LinearMap.ker w :=
    range_relatorKernelEvaluation_primePower_restriction_le_ker_trace
      p hp f n depth k hf hkd g β a b J reps hReps χ hχσ hχτ hβ
  exact exists_injective_h2Trace_of_exact_restriction qJ hqJ hU i w hi
    (le_antisymm hUpper hr)

end JannsenWingberg.FiniteExtensionModel
