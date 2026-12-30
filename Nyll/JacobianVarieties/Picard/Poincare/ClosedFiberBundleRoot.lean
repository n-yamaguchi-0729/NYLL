/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.Poincare.ClosedFiberPicardRoot
public import Nyll.JacobianVarieties.Picard.AlgebraicEquivalence.ClosedFiberPicardZero
public import Nyll.JacobianVarieties.Picard.Divisors.ClosedFiberPointDivisorLift

/-! # Lifting a closed-fibre tensor root of a line bundle -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

universe u

private def bundleTensorPow {R : Type u} [CommRing R]
    {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {T : Scheme.{u}} {t : T ⟶ Spec (.of R)}
    (M : RigidifiedLineBundle c ε t) : ℕ → RigidifiedLineBundle c ε t
  | 0 => .unit t
  | n + 1 => (bundleTensorPow M n).tensor M

private theorem bundleTensorPow_L {R : Type u} [CommRing R]
    {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {T : Scheme.{u}} {t : T ⟶ Spec (.of R)}
    (M : RigidifiedLineBundle c ε t) (n : ℕ) :
    (bundleTensorPow M n).L = M.L.tensorPow n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (bundleTensorPow M n).L ⊗ M.L = M.L.tensorPow n ⊗ M.L
    rw [ih]

private def tensorPowUnitIso {X : Scheme.{u}} :
    (n : ℕ) → (𝟙_ X.Modules : X.Modules).tensorPow n ≅ 𝟙_ X.Modules
  | 0 => Iso.refl _
  | n + 1 => (tensorPowUnitIso n ⊗ᵢ Iso.refl _) ≪≫ λ_ _

private def tensorPowTensorIso {X : Scheme.{u}} (A B : X.Modules) :
    (n : ℕ) → (A ⊗ B).tensorPow n ≅ A.tensorPow n ⊗ B.tensorPow n
  | 0 => (λ_ _).symm
  | n + 1 =>
    (tensorPowTensorIso A B n ⊗ᵢ Iso.refl _) ≪≫
      ⟨tensorμ (A.tensorPow n) (B.tensorPow n) A B, tensorδ (A.tensorPow n) (B.tensorPow n) A B,
        tensorμ_tensorδ _ _ _ _, tensorδ_tensorμ _ _ _ _⟩

/-- A lift of a prescribed closed-fibre root can be corrected by a
Picard-zero bundle to have the required tensor power on the whole family. -/
theorem exists_tensorRoot_of_liftable_closedFiber_bundle
    {R : Type u} [CommRing R] [IsNoetherianRing R] [HenselianLocalRing R]
    {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {D : RelativePic0Designation R c}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    [Smooth D.toBase] [IsProper D.toBase]
    (n : ℕ) (hn : IsUnit (n : R))
    (M Q : RigidifiedLineBundle c ε (𝟙 (Spec (.of R)))) :
    let s := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
    let ρ : SchemeHomOver s (𝟙 (Spec (.of R))) := ⟨s, Category.comp_id s⟩
    ∀ (N : RigidifiedLineBundle c ε s),
      Nonempty ((Q.pullbackAlong ρ).L ≅ N.L) →
      Nonempty (N.L.tensorPow n ≅ (M.pullbackAlong ρ).L) →
      ∃ L : RigidifiedLineBundle c ε (𝟙 (Spec (.of R))),
        Nonempty (L.L.tensorPow n ≅ M.L) ∧ Nonempty ((L.pullbackAlong ρ).L ≅ N.L) := by
  intro s ρ N hQ hN
  let t := 𝟙 (Spec (.of R))
  let U := RigidifiedLineBundle.unit (c := c) (ε := ε) s
  let P := bundleTensorPow Q n
  let eP : P.L ≅ Q.L.tensorPow n := eqToIso (bundleTensorPow_L Q n)
  obtain ⟨Qinv, ⟨eInv⟩⟩ := P.exists_tensor_iso_unit
  let B := M.tensor Qinv
  let r := baseChangeSnd c ρ
  let ePR : (P.pullbackAlong ρ).L ≅ N.L.tensorPow n :=
    (Scheme.Modules.pullback r).mapIso eP ≪≫ Scheme.Modules.pullbackTensorPowIso r Q.L n ≪≫
      Scheme.Modules.tensorPowMapIso hQ.some n
  let eBR : (B.pullbackAlong ρ).L ≅ U.L :=
    (M.nonempty_tensor_pullbackAlong_iso ρ Qinv).some ≪≫
      ((hN.some.symm ≪≫ ePR.symm) ⊗ᵢ Iso.refl _) ≪≫
      (P.nonempty_tensor_pullbackAlong_iso ρ Qinv).some.symm ≪≫
      (Scheme.Modules.pullback r).mapIso eInv ≪≫ Scheme.Modules.pullbackUnitIso r
  have hB := fibrewiseAlgEquivZero_of_trivial_closedFiber c ε B ⟨eBR⟩
  obtain ⟨K, _, ⟨eK⟩, ⟨eKR⟩⟩ :=
    h.exists_tensorRoot_of_prescribed_closedFiber n hn B hB U
      (fibrewiseAlgEquivZero_unit s) ⟨tensorPowUnitIso n ≪≫ eBR.symm⟩
  let eInv' : Qinv.L ⊗ P.L ≅ 𝟙_ _ :=
    β_ _ _ ≪≫ eInv
  refine ⟨K.tensor Q, ?_, ?_⟩
  · exact ⟨tensorPowTensorIso K.L Q.L n ≪≫ (eK ⊗ᵢ eP.symm) ≪≫
      α_ M.L Qinv.L P.L ≪≫ (Iso.refl _ ⊗ᵢ eInv') ≪≫ ρ_ _⟩
  · exact ⟨(K.nonempty_tensor_pullbackAlong_iso ρ Q).some ≪≫
      (eKR ⊗ᵢ hQ.some) ≪≫ λ_ _⟩

/-- A tensor root on the closed fibre presented by a signed point divisor
lifts to a tensor root on the original curve. -/
theorem exists_tensorRoot_of_closedFiber_pointDivisor
    {R : Type u} [CommRing R] [IsNoetherianRing R] [HenselianLocalRing R]
    {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {D : RelativePic0Designation R c}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    [Smooth D.toBase] [IsProper D.toBase]
    (n : ℕ) (hn : IsUnit (n : R))
    (M : RigidifiedLineBundle c ε (𝟙 (Spec (.of R)))) :
    let s := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
    let ρ : SchemeHomOver s (𝟙 (Spec (.of R))) := ⟨s, Category.comp_id s⟩
    ∀ (N : RigidifiedLineBundle c ε s) (d : List (Bool × SchemeHomOver s c)),
      Nonempty (N.L ≅ signedPointDivisorBundle c d) →
      Nonempty (N.L.tensorPow n ≅ (M.pullbackAlong ρ).L) →
      ∃ L : RigidifiedLineBundle c ε (𝟙 (Spec (.of R))),
        Nonempty (L.L.tensorPow n ≅ M.L) ∧ Nonempty ((L.pullbackAlong ρ).L ≅ N.L) := by
  intro s ρ N d hD hN
  obtain ⟨Q, ⟨eQ⟩⟩ := exists_lift_signedPointDivisorBundle c ε d
  exact h.exists_tensorRoot_of_liftable_closedFiber_bundle n hn M Q N
    ⟨eQ ≪≫ hD.some.symm⟩ hN

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic
