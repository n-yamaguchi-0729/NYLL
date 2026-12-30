/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Util.WithWeakNamespace
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroGroupCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel

/-!
# Prime-to-characteristic torsion points from fibrewise finiteness
-/

@[expose] public section

section ProofImplementation

namespace JacobianVarieties.Picard.Proofs.PrimeToCharacteristicTorsion

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard
  NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj

with_weak_namespace _root_.AlgebraicGeometry.RelPicard.RepresentsRelSubPic
theorem exists_nsmul_eq_one_not_dvd_of_forall_fibre_exists_pow_eq_one
    {C : Scheme.{0}} (c : C ⟶ Spec (CommRingCat.of ℤ))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℤ))) c)
    (D : RelativePic0Designation ℤ c)
    (hD : RepresentsRelSubPic c ε (algEquivZeroGroupCut c ε).toSubPicCondition D) (p : ℕ)
    (hfin : ∀ (K : Type) [Field K] [CharP K p] [IsAlgClosed K], (∀ u : Kˣ, IsOfFinOrder u) →
      let := (algEquivZeroGroupCut c ε).commGroupObj
        (Opposite.op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℤ K)))))
      ∀ ξ : (relSubPicPresheaf c ε (algEquivZeroGroupCut c ε).toSubPicCondition).obj
          (Opposite.op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℤ K))))),
        ∃ m : ℕ, 0 < m ∧ ¬ p ∣ m ∧ ξ ^ m = 1)
    (K : Type) [Field K] [CharP K p] [IsAlgClosed K] (hK : ∀ u : Kˣ, IsOfFinOrder u)
    (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap ℤ K))) D.toBase) :
    ∃ m : ℕ, 0 < m ∧ ¬ p ∣ m ∧ hD.relativeGroupLaw.nsmul _ m x = hD.relativeGroupLaw.one _ := by
  let t := Spec.map (CommRingCat.ofHom (algebraMap ℤ K))
  let _ := hD.relativeGroupLaw.pointGroup t
  let _ := (algEquivZeroGroupCut c ε).commGroupObj (Opposite.op (Over.mk t))
  let e := hD.pointMulEquiv t
  obtain ⟨m, hm, hpm, hkill⟩ := hfin K hK (e x)
  refine ⟨m, hm, hpm, ?_⟩
  rw [← hD.relativeGroupLaw.pointGroup_pow_eq_nsmul t x]
  exact e.injective ((map_pow e x m).trans (hkill.trans (map_one e).symm))
end JacobianVarieties.Picard.Proofs.PrimeToCharacteristicTorsion
end ProofImplementation
