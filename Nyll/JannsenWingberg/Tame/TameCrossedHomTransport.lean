/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.CrossedHomTransport
public import Nyll.JannsenWingberg.Tame.TameCrossedHom
public import Mathlib.Topology.Algebra.Module.TransferInstance
public import Mathlib.Algebra.Group.Shrink
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Topology.Instances.Shrink
public import Mathlib.RepresentationTheory.Continuous.TopRep
public import Mathlib.Algebra.Module.LinearMap.Defs

/-! # The tame crossed-Hom count on the original tame quotient -/

public section

namespace JannsenWingberg.TamePresentation

open ContinuousCohomology

universe u

/-- A specified full tame equivalence transfers the count to the original
quotient and original coefficient action, even when their universe is larger.
Only the finite coefficient is canonically shrunk during the calculation. -/
theorem card_tameCrossedHom_of_continuousEquiv
    (p q : ℕ) [Fact p.Prime] (hpq : p ∣ q)
    {T : Type u} [Group T] [TopologicalSpace T]
    (eT : Carrier q ≃ₜ* T) (A : TopRep.{u} ℤ T) [Finite A] [DiscreteTopology A]
    (hA : Continuous (fun ta : T × A => A.ρ ta.1 ta.2)) (hpA : ∀ x : A, p • x = 0) :
    Nat.card (CrossedHom A) = Nat.card A := by
  let : Module ℤ A := A.hV2
  let smallA : Small.{0} A := inferInstance
  let eA : Shrink.{0} A ≃ₜ+ A :=
    { toAddEquiv := Shrink.addEquiv
      continuous_toFun := (Shrink.homeomorph A).symm.continuous
      continuous_invFun := (Shrink.homeomorph A).continuous }
  let : DiscreteTopology (Shrink.{0} A) := eA.symm.toHomeomorph.discreteTopology
  let ρ : ContRepresentation ℤ (Carrier q) (Shrink.{0} A) := ⟨{
    toFun := fun t =>
      { toLinearMap := (eA.symm.toAddMonoidHom.comp
          ((A.ρ (eT t)).toLinearMap.toAddMonoidHom.comp eA.toAddMonoidHom)).toIntLinearMap
        cont := eA.symm.continuous.comp ((A.ρ (eT t)).continuous.comp eA.continuous) }
    map_one' := by
      apply ContinuousLinearMap.ext
      intro x
      change eA.symm (A.ρ (eT 1) (eA x)) = x
      simp only [map_one, one_apply_eq_self, eA.symm_apply_apply]
    map_mul' := by
      intro t z
      apply ContinuousLinearMap.ext
      intro x
      change eA.symm (A.ρ (eT (t * z)) (eA x)) =
        eA.symm (A.ρ (eT t) (eA (eA.symm (A.ρ (eT z) (eA x)))))
      rw [map_mul eT, eA.apply_symm_apply]
      exact congrArg eA.symm
        (DFunLike.congr_fun (map_mul A.ρ (eT t) (eT z)) (eA x)) }⟩
  let A₀ : TopRep.{0} ℤ (Carrier q) := TopRep.of ρ
  let : Finite A₀ := inferInstanceAs (Finite (Shrink.{0} A))
  let : DiscreteTopology A₀ := inferInstanceAs (DiscreteTopology (Shrink.{0} A))
  have hA₀ : Continuous (fun ta : Carrier q × A₀ => A₀.ρ ta.1 ta.2) :=
    eA.symm.continuous.comp (hA.comp
      ((eT.continuous.comp continuous_fst).prodMk (eA.continuous.comp continuous_snd)))
  have hpA₀ (x : A₀) : p • x = 0 := by
    apply eA.injective
    change eA (p • x) = eA 0
    rw [map_nsmul, map_zero, hpA]
  have hCount : Nat.card (CrossedHom A) = Nat.card (CrossedHom A₀) :=
    card_crossedHom_eq_of_actionEquiv A A₀ eT eA.symm (fun t x => by
      change eA.symm (A.ρ (eT t) x) = eA.symm (A.ρ (eT t) (eA (eA.symm x)))
      rw [eA.apply_symm_apply])
  exact hCount.trans ((card_tameCrossedHom p q hpq A₀ hA₀ hpA₀).trans
    (Nat.card_congr eA.toEquiv))

end JannsenWingberg.TamePresentation
