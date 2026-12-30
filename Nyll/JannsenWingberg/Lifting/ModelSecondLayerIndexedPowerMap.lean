/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.ModelSecondLayerPowerMap
public import Nyll.JannsenWingberg.Lifting.ScalarIndexedPowerProjection
public import Nyll.JannsenWingberg.FiniteAlgebra.PowerExteriorTransport
public import Mathlib.Algebra.Group.IsCommutative
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.RepresentationTheory.Intertwining

/-! # Indexed coordinates for the actual second-layer power map

The canonical equivalence from the double type tag to the indexed vector space
transports the first representation and the domain of the power/exterior map.
The kernel, its module, and its tame action are the values of the original
second-to-first quotient construction.
-/

public section

namespace JannsenWingberg.Model

open ClassFieldTower.ProP ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)
open scoped IsMulCommutative commutatorElement

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier p))

/-- The actual second-to-first quotient supplies its power and exterior map in
the original indexed first-layer coordinates. Its central kernel module and
tame action are inherited once from the same quotient. -/
theorem exists_secondLayerIndexedPowerCommutatorMap (hp : Odd p) {d : ℕ} :
    let X := (markedPreimage (tameProjection p h) J).toSubgroup
    ∀ (r : X →ₜ* Multiplicative (Fin d → ZMod p)), Function.Surjective r →
      r.toMonoidHom.ker = closedPowerCommutator p X →
    let N := (LowerQCentral.term (G := X) p 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ (q₂ : X ⧸ N →ₜ* Multiplicative (Fin d → ZMod p)), q₂.comp j = r →
    let B := q₂.toMonoidHom.ker
    ∃ hc : IsMulCommutative B,
      let : IsMulCommutative B := hc
      ∃ hpB : ∀ b : B, b ^ p = 1,
        let : Module (ZMod p) (Additive B) :=
          AddCommGroup.zmodModule (fun x => hpB x.toMul)
        ∃ (ρ : Representation (ZMod p) (TamePresentation.Carrier p ⧸ J.toSubgroup)
            (Fin d → ZMod p))
          (σ : Representation (ZMod p) (TamePresentation.Carrier p ⧸ J.toSubgroup)
            (Additive B))
          (θ : (ρ.prod (exteriorSquareRepresentation ρ)).IntertwiningMap σ),
          (∀ (t : TamePresentation.Carrier p) (x : X ⧸ N),
            (ρ (quotientProj J t)).toFun (q₂ x).toAdd =
              (q₂ (secondLayerTameConjugation p h J t x)).toAdd) ∧
          (∀ (t : TamePresentation.Carrier p) (b : Additive B),
            ((σ (quotientProj J t)).toFun b).toMul.val =
              secondLayerTameConjugation p h J t b.toMul.val) ∧
          Function.Surjective θ.toLinearMap.toFun ∧
          (∀ x : X ⧸ N, (θ.toLinearMap.toFun ((q₂ x).toAdd, 0)).toMul.val = x ^ p) ∧
          ∀ x y : X ⧸ N,
            (θ.toLinearMap.toFun (0, exteriorPower.ιMulti (ZMod p) 2
              ![(q₂ x).toAdd, (q₂ y).toAdd])).toMul.val = ⁅x, y⁆ := by
  intro X r hr hKer N inst j q₂ hqr B
  let : Module (ZMod p) (Additive (Multiplicative (Fin d → ZMod p))) :=
    inferInstanceAs (Module (ZMod p) (Fin d → ZMod p))
  obtain ⟨hc, hPower⟩ := exists_secondLayerPowerCommutatorMap p h J hp r hr hKer q₂ hqr
  refine ⟨hc, ?_⟩
  intro instComm
  obtain ⟨hpB, hPower⟩ := hPower
  refine ⟨hpB, ?_⟩
  intro instModule
  obtain ⟨ρTag, σ, θTag, hρTag, hσ, hθTag, hPowTag, hCommTag⟩ := hPower
  obtain ⟨ρ, eTag, heTag⟩ := exists_indexedPowerRepresentationEquiv p ρTag
  let θ : (ρ.prod (exteriorSquareRepresentation ρ)).IntertwiningMap σ :=
    transportPowerExteriorMap eTag θTag
  have hρ (t : TamePresentation.Carrier p) (x : X ⧸ N) :
      (ρ (quotientProj J t)).toFun (q₂ x).toAdd =
        (q₂ (secondLayerTameConjugation p h J t x)).toAdd := by
    have ht := Representation.IntertwiningMap.isIntertwining ρTag ρ
      eTag.toIntertwiningMap (quotientProj J t) (Additive.ofMul (q₂ x))
    calc
      ρ (quotientProj J t) (q₂ x).toAdd =
          ρ (quotientProj J t) (eTag (Additive.ofMul (q₂ x))) :=
        congrArg (ρ (quotientProj J t)) (heTag (Additive.ofMul (q₂ x))).symm
      _ = eTag (ρTag (quotientProj J t) (Additive.ofMul (q₂ x))) := ht.symm
      _ = eTag (Additive.ofMul (q₂ (secondLayerTameConjugation p h J t x))) :=
        congrArg eTag (hρTag t x)
      _ = (q₂ (secondLayerTameConjugation p h J t x)).toAdd := heTag _
  have hθ : Function.Surjective θ.toLinearMap.toFun :=
    transportPowerExteriorMap_surjective eTag θTag hθTag
  have hPow (x : X ⧸ N) :
      (θ.toLinearMap.toFun ((q₂ x).toAdd, 0)).toMul.val = x ^ p := by
    have hv := transportPowerExteriorMap_apply_power eTag θTag (Additive.ofMul (q₂ x))
    have hInput :
        (eTag (Additive.ofMul (q₂ x)), (0 : ⋀[ZMod p]^2 (Fin d → ZMod p))) =
          ((q₂ x).toAdd, 0) :=
      Prod.ext (heTag (Additive.ofMul (q₂ x))) rfl
    have hValue := congrArg θ.toLinearMap hInput
    exact (congrArg (fun b : Additive B => b.toMul.val)
      (hValue.symm.trans hv)).trans (hPowTag x)
  have hComm (x y : X ⧸ N) :
      (θ.toLinearMap.toFun (0, exteriorPower.ιMulti (ZMod p) 2
        ![(q₂ x).toAdd, (q₂ y).toAdd])).toMul.val = ⁅x, y⁆ := by
    have hv := transportPowerExteriorMap_apply_exterior eTag θTag
      (Additive.ofMul (q₂ x)) (Additive.ofMul (q₂ y))
    have hWedge := congrArg₂
      (fun v w : Fin d → ZMod p => exteriorPower.ιMulti (ZMod p) 2 ![v, w])
      (heTag (Additive.ofMul (q₂ x))) (heTag (Additive.ofMul (q₂ y)))
    have hInput :
        ((0 : Fin d → ZMod p), exteriorPower.ιMulti (ZMod p) 2
          ![eTag (Additive.ofMul (q₂ x)), eTag (Additive.ofMul (q₂ y))]) =
        (0, exteriorPower.ιMulti (ZMod p) 2 ![(q₂ x).toAdd, (q₂ y).toAdd]) :=
      Prod.ext rfl hWedge
    have hValue := congrArg θ.toLinearMap hInput
    exact (congrArg (fun b : Additive B => b.toMul.val)
      (hValue.symm.trans hv)).trans (hCommTag x y)
  exact ⟨ρ, σ, θ, hρ, hσ, hθ, hPow, hComm⟩

end JannsenWingberg.Model
