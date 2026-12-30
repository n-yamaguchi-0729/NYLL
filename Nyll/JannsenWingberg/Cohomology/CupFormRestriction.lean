/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ProP.PresentationQuotientEquiv
public import Nyll.GaloisCohomology.ProP.ContinuousH1CupProductRestriction
public import Nyll.ProCGroups.ProP.ContinuousH1
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.LinearAlgebra.Dual.Defs

/-! # Zero cup values across the same continuous group equivalence

The cohomology equivalence is constructed from the supplied group equivalence.
Cup naturality then detects zero in the caller's original trace and form.
-/

public section

namespace JannsenWingberg

open ClassFieldTower.ProP ClassFieldTower.Cohomology

attribute [local instance] continuousH1ZModModule

universe u

variable (p : ℕ)

/-- A cup value vanishing after restriction through the given group equivalence
vanishes in the same supplied form. The degree-two comparison is constructed. -/
theorem cupForm_eq_zero_of_equivRestriction
    {G₁ G₂ : Type u} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    (A : G₂ ≃ₜ* G₁)
    (tr : continuousCohomologyZModPLifted p G₁ 2 ≃+ ZMod p)
    (b : ContinuousH1ZMod (p := p) (G := G₁) ≃ₗ[ZMod p]
      Module.Dual (ZMod p) (ContinuousH1ZMod (p := p) (G := G₁)))
    (hb : ∀ x y, b x y =
      tr (continuousH1CupProductLifted (p := p) (G := G₁) x y)) :
    let f : G₂ →ₜ* G₁ := A.toContinuousMonoidHom
    ∀ (x y : ContinuousH1ZMod (p := p) (G := G₁)),
      continuousH1CupProductLifted (p := p) (G := G₂)
        (continuousH1ZModRestriction (p := p) f x)
        (continuousH1ZModRestriction (p := p) f y) = 0 → b x y = 0 := by
  intro f x y hz
  let e₂ := continuousCohomologyZModPLiftedLinearEquiv (p := p) A 2
  have hm : e₂ (continuousH1CupProductLifted (p := p) (G := G₁) x y) = 0 :=
    (continuousCohomologyZModPMapLifted_continuousH1Cup (p := p) f x y).trans hz
  have hZero := e₂.injective (hm.trans (map_zero e₂).symm)
  exact (hb x y).trans ((congrArg tr hZero).trans (map_zero tr))

end JannsenWingberg
