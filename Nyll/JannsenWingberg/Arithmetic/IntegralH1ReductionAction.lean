/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.IntegralH1Reduction
public import Nyll.JannsenWingberg.Lifting.SectionH1Action
public import Nyll.ProCGroups.ProP.ContinuousH1

/-! # The original scalar and section actions commute with coefficient reduction -/

public section

open ClassFieldTower.ProP

namespace JannsenWingberg.Arithmetic

attribute [local instance] continuousH1ZModModule

/-- The original H1 coefficient reduction is semilinear for the actual
coefficient ring map and the canonical module structures. -/
theorem reduceZModCharacter_smul
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {m n : ℕ} (h : m ∣ n) (a : ZMod n)
    (c : ContinuousH1ZMod (p := n) (G := G)) :
    reduceZModCharacter h (a • c) =
      ZMod.castHom h (ZMod m) a • reduceZModCharacter h c := by
  apply ContinuousAddMonoidHom.ext
  intro x
  let evn : ContinuousH1ZMod (p := n) (G := G) →ₗ[ZMod n] ZMod n :=
    ({ toFun := fun z => z x
       map_zero' := rfl
       map_add' := fun _ _ => rfl } :
      ContinuousH1ZMod (p := n) (G := G) →+ ZMod n).toZModLinearMap n
  let evm : ContinuousH1ZMod (p := m) (G := G) →ₗ[ZMod m] ZMod m :=
    ({ toFun := fun z => z x
       map_zero' := rfl
       map_add' := fun _ _ => rfl } :
      ContinuousH1ZMod (p := m) (G := G) →+ ZMod m).toZModLinearMap m
  let r := ZMod.castHom h (ZMod m)
  change r ((a • c) x) = (r a • reduceZModCharacter h c) x
  rw [show (a • c) x = a * c x from evn.map_smul a c,
    show (r a • reduceZModCharacter h c) x = r a * reduceZModCharacter h c x from
      evm.map_smul (r a) (reduceZModCharacter h c)]
  exact map_mul r a (c x)

/-- Reduction retains the same chosen section and finite quotient action,
including its inverse-conjugation convention. -/
theorem reduceZModCharacter_sectionConjugation
    {E T : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [Group T] [TopologicalSpace T] {m n : ℕ} (h : m ∣ n)
    (π : E →ₜ* T) (s : T →ₜ* E) (hs : π.comp s = ContinuousMonoidHom.id T)
    (J : Subgroup T) [J.Normal] (δ : T ⧸ J)
    (c : ContinuousH1ZMod (p := n) (G := J.comap π.toMonoidHom)) :
    reduceZModCharacter h (sectionConjugationH1 n π s hs J δ c) =
      sectionConjugationH1 m π s hs J δ (reduceZModCharacter h c) := by
  obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective J δ
  apply ContinuousAddMonoidHom.ext
  intro x
  have hl := sectionConjugationH1_apply n π s hs J t c x.toMul
  have hr := sectionConjugationH1_apply m π s hs J t (reduceZModCharacter h c) x.toMul
  exact (congrArg (ZMod.castHom h (ZMod m)) hl).trans hr.symm

end JannsenWingberg.Arithmetic
