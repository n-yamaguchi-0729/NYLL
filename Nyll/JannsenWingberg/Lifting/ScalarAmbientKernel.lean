/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.ScalarTargetReduction

/-! # The two scalar power coordinates above the first ambient stage -/

public section
noncomputable section

namespace JannsenWingberg.Model

variable (Q : ℕ+)

local notation "R" => ZMod (Q : ℕ)
local notation "R₂" => ZMod ((Q : ℕ) ^ 2)

private theorem exists_integralSquareInclusion (a : R₂) (ha : integralSquareReduction Q a = 0) :
    ∃ x : R, integralSquareInclusion Q x = a := by
  change a ∈ (integralSquareInclusion Q).range
  rw [← integralSquareReduction_ker Q]
  exact ha

variable {S Δ F : Type*} [Group S] [Group Δ] [Group F]

/-- For the supplied full scalar action, the kernel over the first ambient
quotient is exactly the two original scalar power lines. Every regular
coordinate is zero, at the same positive coefficient and same target. -/
theorem exists_scalarAmbientKernelEquiv_of_action (I : Type*)
    (q : S →* Δ)
    (α : S →* MulAut (Multiplicative (ScalarRegularCoefficients (Q : ℕ) I)))
    (hα : ∀ t, q t = 1 → α t = 1) (eC : Multiplicative R₂ ≃* q.ker)
    (f : Multiplicative (ScalarRegularCoefficients (Q : ℕ) I) ⋊[α] S →* F)
    (hLe : f.ker ≤ (q.comp SemidirectProduct.rightHom).ker) :
    let N := (q.comp (SemidirectProduct.rightHom :
      Multiplicative (ScalarRegularCoefficients (Q : ℕ) I) ⋊[α] S →* S)).ker
    let c := (semidirectKernelEquiv q α hα).trans
      (eC.symm.prodCongr (MulEquiv.refl _))
    let red := (scalarCoordinateReduction (Q : ℕ) I).comp c.toMonoidHom
    (∀ x : N, f x.val = 1 ↔ red x = 1) →
    ∃ e : Multiplicative (R × R) ≃* f.ker,
      ∀ a, c ⟨(e a).val, hLe (e a).property⟩ =
        (Multiplicative.ofAdd (integralSquareInclusion Q a.toAdd.1),
          Multiplicative.ofAdd (integralSquareInclusion Q a.toAdd.2, 0)) := by
  intro N c red hKer
  let inc := integralSquareInclusion Q
  let i : Multiplicative (R × R) →* ScalarKernelCoordinates (Q : ℕ) I :=
    (inc.comp (AddMonoidHom.fst R R)).toMultiplicative.prod
      ((inc.comp (AddMonoidHom.snd R R)).prod (0 : R × R →+ (I → R))).toMultiplicative
  let j : Multiplicative (R × R) →* N := c.symm.toMonoidHom.comp i
  have hj (a : Multiplicative (R × R)) : c (j a) = i a := c.apply_symm_apply (i a)
  have hzero (x : R) : integralSquareReduction Q (inc x) = 0 := by
    change inc x ∈ (integralSquareReduction Q).toAddMonoidHom.ker
    rw [integralSquareReduction_ker]
    exact ⟨x, rfl⟩
  have hji (a : Multiplicative (R × R)) : (j a).val ∈ f.ker := by
    apply (hKer (j a)).2
    change scalarCoordinateReduction (Q : ℕ) I (c (j a)) = 1
    rw [hj]
    apply Prod.ext
    · exact congrArg Multiplicative.ofAdd (hzero a.toAdd.1)
    · apply Multiplicative.toAdd.injective
      exact Prod.ext (hzero a.toAdd.2) rfl
  let k := (N.subtype.comp j).codRestrict f.ker hji
  have hkc (a : Multiplicative (R × R)) : c ⟨(k a).val, hLe (k a).property⟩ = i a := hj a
  have hkInj : Function.Injective k := by
    intro a b h
    have he := (hkc a).symm.trans
      ((congrArg (fun x : f.ker => c ⟨x.val, hLe x.property⟩) h).trans (hkc b))
    apply Multiplicative.toAdd.injective
    exact Prod.ext
      (integralSquareInclusion_injective Q (congrArg (fun x => x.1.toAdd) he))
      (integralSquareInclusion_injective Q (congrArg (fun x => x.2.toAdd.1) he))
  have hkSurj : Function.Surjective k := by
    intro b
    let x : N := ⟨b.val, hLe b.property⟩
    let y := c x
    have hy : scalarCoordinateReduction (Q : ℕ) I y = 1 := (hKer x).1 b.property
    have hy₁ : integralSquareReduction Q y.1.toAdd = 0 :=
      congrArg (fun a : ScalarFirstCoordinates (Q : ℕ) I => a.1.toAdd) hy
    have hy₂ : integralSquareReduction Q y.2.toAdd.1 = 0 :=
      congrArg (fun a : ScalarFirstCoordinates (Q : ℕ) I => a.2.toAdd.1) hy
    have hyReg : y.2.toAdd.2 = 0 :=
      congrArg (fun a : ScalarFirstCoordinates (Q : ℕ) I => a.2.toAdd.2) hy
    obtain ⟨a₁, ha₁⟩ := exists_integralSquareInclusion Q _ hy₁
    obtain ⟨a₂, ha₂⟩ := exists_integralSquareInclusion Q _ hy₂
    refine ⟨Multiplicative.ofAdd (a₁, a₂), Subtype.ext ?_⟩
    change (j (Multiplicative.ofAdd (a₁, a₂))).val = x.val
    refine congrArg (fun z : N => z.val) (c.injective ?_)
    rw [hj]
    exact Prod.ext (congrArg Multiplicative.ofAdd ha₁)
      (congrArg Multiplicative.ofAdd (Prod.ext ha₂ hyReg.symm))
  exact ⟨MulEquiv.ofBijective k ⟨hkInj, hkSurj⟩, hkc⟩


variable (p : ℕ) [Fact p.Prime]

attribute [local instance] regularPrimeSquareModule

/-- The kernel over the first ambient stage consists of the two scalar power lines,
with their specified coordinates and zero regular coordinate. -/
theorem exists_scalarAmbientKernelEquiv (q : S →* Δ) (β : Δ →* (ZMod (p ^ 2))ˣ)
    (eC : Multiplicative (ZMod (p ^ 2)) ≃* q.ker) (f : ScalarRegularTarget p q β →* F)
    (hLe : f.ker ≤ (scalarRegularTargetProjection p q β).ker)
    (hKer : ∀ x : (scalarRegularTargetProjection p q β).ker,
      f x.val = 1 ↔ scalarTargetReduction p q β eC x = 1) :
    ∃ e : Multiplicative (ZMod p × ZMod p) ≃* f.ker,
      ∀ a, scalarTargetKernelCoordinates p q β eC ⟨(e a).val, hLe (e a).property⟩ =
        (Multiplicative.ofAdd (modPSquareInclusion p a.toAdd.1),
          Multiplicative.ofAdd (modPSquareInclusion p a.toAdd.2, 0)) := by
  obtain ⟨e, he⟩ := exists_scalarAmbientKernelEquiv_of_action
    ⟨p, (Fact.out : p.Prime).pos⟩ Δ q
    (multiplicativeLinearAction (A := ScalarRegularCoefficients p Δ) (scalarRegularAction p q β))
    (scalarRegularMulAction_eq_one p q β) eC f hLe hKer
  have hInc (x : ZMod p) :
      integralSquareInclusion ⟨p, (Fact.out : p.Prime).pos⟩ x = modPSquareInclusion p x := by
    let Qp : ℕ+ := ⟨p, (Fact.out : p.Prime).pos⟩
    have hInt : integralSquareInclusion Qp (x.val : ZMod p) =
        ((p * x.val : ℕ) : ZMod (p ^ 2)) := integralSquareInclusion_natCast Qp x.val
    exact (congrArg (integralSquareInclusion Qp) (ZMod.natCast_zmod_val x)).symm.trans
      (hInt.trans ((modPSquareInclusion_natCast p x.val).symm.trans
        (congrArg (modPSquareInclusion p) (ZMod.natCast_zmod_val x))))
  refine ⟨e, fun x => (he x).trans ?_⟩
  exact Prod.ext (congrArg Multiplicative.ofAdd (hInc x.toAdd.1))
    (congrArg Multiplicative.ofAdd (Prod.ext (hInc x.toAdd.2) rfl))

end JannsenWingberg.Model
