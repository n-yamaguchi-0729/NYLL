/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.ClassTwoKernelCharacter
public import Nyll.JannsenWingberg.Lifting.FiniteCentralPushout

/-! # The scalar pushout of a class-two kernel character -/

public section

noncomputable section

namespace JannsenWingberg

open ClassFieldTower.Cohomology ClassFieldTower.ProP
open ClassFieldTower.ProP.FreeProPH2Cocycle
open scoped BigOperators commutatorElement

variable {p d : ℕ}
local notation "V" => Multiplicative (Fin d → ZMod p)
local notation "R" => Multiplicative (ZMod p)

attribute [local instance] ClassFieldTower.ProP.continuousH1ZModModule

private theorem class_eq_zero_of_classTwoKernelCharacter (hp : 0 < p)
    {G E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [Group E] [TopologicalSpace E] [DiscreteTopology E]
    (r : G →ₜ* V) (q : E →ₜ* V) (hq : Function.Surjective q)
    (f : G →ₜ* E) (hf : q.comp f = r) (hCentral : q.toMonoidHom.ker ≤ Subgroup.center E)
    (y : Fin d → E) (hy : ∀ i, q (y i) = finiteClassTwoBasis i)
    (b : Fin d → ZMod p) (c : Fin d → Fin d → ZMod p) (χ : q.toMonoidHom.ker →* R)
    (hχPow : ∀ i (x : q.toMonoidHom.ker), x.val = y i ^ p → (χ x).toAdd = b i)
    (hχComm : ∀ i j, i < j → ∀ x : q.toMonoidHom.ker, x.val = ⁅y i, y j⁆ → (χ x).toAdd = c i j)
    (zG : trivialZModPCocyclesLifted p G 2) :
    let a (i : Fin d) := continuousH1ZModRestriction (p := p) r (finiteCoordinateCharacter i)
    let w (k : Fin d × Fin d) := if k.1 < k.2 then -c k.1 k.2 else 0
    (∀ x y₀ : G, (normalizedCocycle zG x y₀).down =
      (∑ i, b i * (show ZMod p from integralSquareCarry ⟨p, hp⟩
        (a i (Additive.ofMul x)) (a i (Additive.ofMul y₀)))) +
        ∑ k : Fin d × Fin d, w k *
          (a k.2 (Additive.ofMul x) * a k.1 (Additive.ofMul y₀))) →
    ContinuousCohomology.π (trivialZModPLifted p G) 2 zG = 0 := by
  intro a w hz
  let : NeZero p := ⟨hp.ne'⟩
  let t : FiniteCentralPushout.InvariantCharacter q.toMonoidHom.ker R :=
    { hom := χ
      conj_invariant := fun g x => congrArg χ (Subtype.ext (by
        change g * x.val * g⁻¹ = x.val
        rw [Subgroup.mem_center_iff.mp (hCentral x.property), mul_inv_cancel_right])) }
  let P := FiniteCentralPushout.Carrier t
  let : DiscreteTopology P := QuotientGroup.discreteTopology (isOpen_discrete _)
  let e := QuotientGroup.quotientKerEquivOfSurjective q.toMonoidHom hq
  let ρ : P →ₜ* V := ⟨e.toMonoidHom.comp (FiniteCentralPushout.projection t),
    continuous_of_discreteTopology⟩
  let β : E →ₜ* P := ⟨FiniteCentralPushout.ambient t, continuous_of_discreteTopology⟩
  let j := FiniteCentralPushout.coefficient t
  have hρβ (x : E) : ρ (β x) = q x := rfl
  have hCenter : j.range ≤ Subgroup.center P := by
    rintro _ ⟨k, rfl⟩
    exact Subgroup.mem_center_iff.mpr fun x =>
      (FiniteCentralPushout.coefficient_commute t k x).eq.symm
  have hRange : j.range = ρ.toMonoidHom.ker := by
    rw [← FiniteCentralPushout.projection_ker_eq_range]
    ext x
    change FiniteCentralPushout.projection t x = 1 ↔ e (FiniteCentralPushout.projection t x) = 1
    rw [← map_one e, e.injective.eq_iff]
  have hPow (i : Fin d) : (y i) ^ p ∈ q.toMonoidHom.ker := by
    apply MonoidHom.mem_ker.mpr
    change q (y i ^ p) = 1
    rw [map_pow, hy i]
    exact finiteCoordinateQuotient_pow _
  have hComm (j i : Fin d) : ⁅y j, y i⁆ ∈ q.toMonoidHom.ker := by
    apply MonoidHom.mem_ker.mpr
    change q.toMonoidHom ⁅y j, y i⁆ = 1
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
  let bracket (j i : Fin d) : q.toMonoidHom.ker := ⟨⁅y j, y i⁆, hComm j i⟩
  let c' (j i : Fin d) := (χ (bracket j i)).toAdd
  have hPowβ (i : Fin d) : j (Multiplicative.ofAdd (b i)) = β (y i) ^ p := by
    let x : q.toMonoidHom.ker := ⟨(y i) ^ p, hPow i⟩
    rw [← map_pow β, ← hχPow i x rfl, ofAdd_toAdd]
    exact (FiniteCentralPushout.ambient_subtype t x).symm
  have hCommβ (j₀ i : Fin d) : j (Multiplicative.ofAdd (c' j₀ i)) = ⁅β (y j₀), β (y i)⁆ := by
    change j (Multiplicative.ofAdd (χ (bracket j₀ i)).toAdd) =
      ⁅β.toMonoidHom (y j₀), β.toMonoidHom (y i)⁆
    rw [ofAdd_toAdd, ← map_commutatorElement]
    exact (FiniteCentralPushout.ambient_subtype t (bracket j₀ i)).symm
  have hc' (i j₀ : Fin d) (hij : i < j₀) : c' j₀ i = -c i j₀ := by
    have h : bracket j₀ i = (bracket i j₀)⁻¹ :=
      Subtype.ext (commutatorElement_inv (y i) (y j₀)).symm
    change (χ (bracket j₀ i)).toAdd = -c i j₀
    rw [h, map_inv, toAdd_inv, hχComm i j₀ hij (bracket i j₀) rfl]
  have hWeight (k : Fin d × Fin d) : (if k.1 < k.2 then c' k.2 k.1 else 0) = w k := by
    change (if k.1 < k.2 then c' k.2 k.1 else 0) = (if k.1 < k.2 then -c k.1 k.2 else 0)
    by_cases hk : k.1 < k.2
    · rw [ite_eq_left hk, ite_eq_left hk, hc' k.1 k.2 hk]
    · rw [ite_eq_right hk, ite_eq_right hk]
  let s (v : V) := finiteCentralSection (fun i => β (y i)) v.toAdd
  have hs (v : V) : ρ (s v) = v := by
    have h := map_finiteCentralSection ρ.toMonoidHom (fun i => β (y i))
      (fun i => (hρβ (y i)).trans (hy i)) v.toAdd
    exact h.trans (ofAdd_toAdd v)
  have hEval (v : V) (i : Fin d) :
      finiteCoordinateCharacter i (Additive.ofMul v) = v.toAdd i :=
    (finiteCoordinateCharacter_apply i (Additive.ofMul v)).trans rfl
  have hFactor := exists_lift_iff_zero_of_normalized_factor ρ r j
    (FiniteCentralPushout.coefficient_injective t) hRange hCenter s hs zG (by
      intro x y₀
      have h := finiteCentralSection_mul_integral_scalar ⟨p, hp⟩ j hCenter (fun i => β (y i)) b c'
        hPowβ hCommβ (r x).toAdd (r y₀).toAdd
      change finiteCentralSection (fun i => β (y i)) (r x).toAdd *
          finiteCentralSection (fun i => β (y i)) (r y₀).toAdd =
        j (Multiplicative.ofAdd
          ((∑ i, b i * (show ZMod p from integralSquareCarry ⟨p, hp⟩
            ((r x).toAdd i) ((r y₀).toAdd i))) +
            ∑ k : Fin d × Fin d, (if k.1 < k.2 then c' k.2 k.1 else (0 : ZMod p)) *
              ((r x).toAdd k.2 * (r y₀).toAdd k.1))) *
          finiteCentralSection (fun i => β (y i)) ((r x).toAdd + (r y₀).toAdd) at h
      simp only [hWeight] at h
      rw [hz x y₀]
      simp only [a, continuousH1ZModRestriction_apply, toMul_ofMul,
        hEval, map_mul r, s, toAdd_mul] at h ⊢
      exact h)
  apply hFactor.mp
  refine ⟨β.comp f, ContinuousMonoidHom.ext fun x => ?_⟩
  exact (hρβ (f x)).trans (DFunLike.congr_fun hf x)

/-- The actual pushout by a central kernel character makes its integral weighted source
class vanish, with the same original map to the first coordinate quotient. -/
theorem integral_cup_bockstein_eq_zero_of_classTwoKernelCharacter
    (Q : ℕ+)
    {G E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [Group E] [TopologicalSpace E] [DiscreteTopology E]
    (r : G →ₜ* Multiplicative (Fin d → ZMod (Q : ℕ)))
    (q : E →ₜ* Multiplicative (Fin d → ZMod (Q : ℕ))) (hq : Function.Surjective q)
    (f : G →ₜ* E) (hf : q.comp f = r) (hCentral : q.toMonoidHom.ker ≤ Subgroup.center E)
    (y : Fin d → E) (hy : ∀ i, q (y i) = finiteClassTwoBasis i)
    (b : Fin d → ZMod (Q : ℕ)) (c : Fin d → Fin d → ZMod (Q : ℕ))
    (χ : q.toMonoidHom.ker →* Multiplicative (ZMod (Q : ℕ)))
    (hχPow : ∀ i (x : q.toMonoidHom.ker), x.val = y i ^ (Q : ℕ) → (χ x).toAdd = b i)
    (hχComm : ∀ i j, i < j → ∀ x : q.toMonoidHom.ker,
      x.val = ⁅y i, y j⁆ → (χ x).toAdd = c i j) :
    let a (i : Fin d) :=
      continuousH1ZModRestriction (p := (Q : ℕ)) r (finiteCoordinateCharacter i)
    let w (k : Fin d × Fin d) := if k.1 < k.2 then -c k.1 k.2 else 0
    ((∑ i, (b i).val • integralBockstein Q (a i)) +
      ∑ k : Fin d × Fin d, (w k).val • continuousH1CupClassLifted (a k.2) (a k.1)) = 0 := by
  intro a w
  let zG := integralCupBocksteinCocycle Q a (fun k => a k.2) (fun k => a k.1) b w
  have hz := class_eq_zero_of_classTwoKernelCharacter Q.pos r q hq f hf hCentral y hy b c χ
    hχPow hχComm zG (by
      intro x y₀
      exact normalizedCocycle_integralCupBocksteinCocycle Q a
        (fun k => a k.2) (fun k => a k.1) b w x y₀)
  rw [classOf_integralCupBocksteinCocycle] at hz
  exact hz

/-- Integral power and commutator values arise from a character of the same second closed
kernel exactly when their actual cup and Bockstein obstruction vanishes. -/
theorem integral_classTwoKernelCharacter_iff_cup_bockstein_eq_zero
    (Q : ℕ+)
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (r : G →ₜ* Multiplicative (Fin d → ZMod (Q : ℕ)))
    (b : Fin d → ZMod (Q : ℕ)) (c : Fin d → Fin d → ZMod (Q : ℕ)) :
    let a (i : Fin d) :=
      continuousH1ZModRestriction (p := (Q : ℕ)) r (finiteCoordinateCharacter i)
    let w (k : Fin d × Fin d) := if k.1 < k.2 then -c k.1 k.2 else 0
    let N := (LowerQCentral.term (G := G) (Q : ℕ) 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ [DiscreteTopology (G ⧸ N)] (q : G ⧸ N →ₜ* Multiplicative (Fin d → ZMod (Q : ℕ)))
      (_hq : q.comp j = r) (_hSurj : Function.Surjective q)
      (_hCentral : q.toMonoidHom.ker ≤ Subgroup.center (G ⧸ N))
      (y : Fin d → G ⧸ N) (_hy : ∀ i, q (y i) = finiteClassTwoBasis i),
      (∃ χ : q.toMonoidHom.ker →* Multiplicative (ZMod (Q : ℕ)),
        (∀ i (x : q.toMonoidHom.ker), x.val = y i ^ (Q : ℕ) → (χ x).toAdd = b i) ∧
        ∀ i j, i < j → ∀ x : q.toMonoidHom.ker,
          x.val = ⁅y i, y j⁆ → (χ x).toAdd = c i j) ↔
      ((∑ i, (b i).val • integralBockstein Q (a i)) +
        ∑ k : Fin d × Fin d, (w k).val • continuousH1CupClassLifted (a k.2) (a k.1)) = 0 := by
  intro a w N inst j _ q hq hSurj hCentral y hy
  refine ⟨?_, exists_classTwoKernelCharacter_of_integral_cup_bockstein_zero Q r b c q hq y hy⟩
  rintro ⟨χ, hχPow, hχComm⟩
  exact integral_cup_bockstein_eq_zero_of_classTwoKernelCharacter Q r q hSurj j hq hCentral
    y hy b c χ hχPow hχComm

variable [Fact p.Prime]

/-- A scalar character of the original prime central kernel makes its original weighted
source class vanish through the same actual scalar pushout. -/
theorem cup_bockstein_eq_zero_of_classTwoKernelCharacter
    {G E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [Group E] [TopologicalSpace E] [DiscreteTopology E]
    (r : G →ₜ* V) (q : E →ₜ* V) (hq : Function.Surjective q)
    (f : G →ₜ* E) (hf : q.comp f = r) (hCentral : q.toMonoidHom.ker ≤ Subgroup.center E)
    (y : Fin d → E) (hy : ∀ i, q (y i) = finiteClassTwoBasis i)
    (b : Fin d → ZMod p) (c : Fin d → Fin d → ZMod p) (χ : q.toMonoidHom.ker →* R)
    (hχPow : ∀ i (x : q.toMonoidHom.ker), x.val = y i ^ p → (χ x).toAdd = b i)
    (hχComm : ∀ i j, i < j → ∀ x : q.toMonoidHom.ker, x.val = ⁅y i, y j⁆ → (χ x).toAdd = c i j) :
    let a (i : Fin d) := continuousH1ZModRestriction (p := p) r (finiteCoordinateCharacter i)
    let w (k : Fin d × Fin d) := if k.1 < k.2 then -c k.1 k.2 else 0
    ((∑ i, (b i).val • modPBockstein p (a i)) +
      ∑ k : Fin d × Fin d, (w k).val • continuousH1CupClassLifted (a k.2) (a k.1)) = 0 := by
  intro a w
  let Q : ℕ+ := ⟨p, (Fact.out : p.Prime).pos⟩
  let : Fact (Nat.Prime (Q : ℕ)) := ⟨(Fact.out : p.Prime)⟩
  have hCarry (x y₀ : ZMod p) :
      integralSquareCarry ⟨p, (Fact.out : p.Prime).pos⟩ x y₀ = modPSquareCarry p x y₀ := by
    simpa only [Q, PNat.mk_coe] using integralSquareCarry_prime Q x y₀
  let zG := cupBocksteinCocycle a (fun k => a k.2) (fun k => a k.1) b w
  have hz := class_eq_zero_of_classTwoKernelCharacter (Fact.out : p.Prime).pos
    r q hq f hf hCentral y hy b c χ hχPow hχComm zG (by
      intro x y₀
      have hNorm := normalizedCocycle_cupBocksteinCocycle a
        (fun k => a k.2) (fun k => a k.1) b w x y₀
      simp only [hCarry] at hNorm ⊢
      exact hNorm)
  rw [classOf_cupBocksteinCocycle] at hz
  exact hz

/-- On the closed second lower `p`-central quotient, a prescribed set of power and
commutator values comes from a kernel character exactly when its source class vanishes. -/
theorem classTwoKernelCharacter_iff_cup_bockstein_eq_zero
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (r : G →ₜ* V) (b : Fin d → ZMod p) (c : Fin d → Fin d → ZMod p) :
    let a (i : Fin d) := continuousH1ZModRestriction (p := p) r (finiteCoordinateCharacter i)
    let w (k : Fin d × Fin d) := if k.1 < k.2 then -c k.1 k.2 else 0
    let N := (LowerQCentral.term (G := G) p 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ [DiscreteTopology (G ⧸ N)] (q : G ⧸ N →ₜ* V) (_hq : q.comp j = r)
      (_hSurj : Function.Surjective q) (_hCentral : q.toMonoidHom.ker ≤ Subgroup.center (G ⧸ N))
      (y : Fin d → G ⧸ N) (_hy : ∀ i, q (y i) = finiteClassTwoBasis i),
      (∃ χ : q.toMonoidHom.ker →* R,
        (∀ i (x : q.toMonoidHom.ker), x.val = y i ^ p → (χ x).toAdd = b i) ∧
        ∀ i j, i < j → ∀ x : q.toMonoidHom.ker, x.val = ⁅y i, y j⁆ → (χ x).toAdd = c i j) ↔
      ((∑ i, (b i).val • modPBockstein p (a i)) +
        ∑ k : Fin d × Fin d, (w k).val • continuousH1CupClassLifted (a k.2) (a k.1)) = 0 := by
  intro a w N inst j _ q hq hSurj hCentral y hy
  refine ⟨?_, exists_classTwoKernelCharacter_of_cup_bockstein_zero r b c q hq y hy⟩
  rintro ⟨χ, hχPow, hχComm⟩
  exact cup_bockstein_eq_zero_of_classTwoKernelCharacter r q hSurj j hq hCentral y hy b c χ
    hχPow hχComm

end JannsenWingberg
