/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Util.WithWeakNamespace
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroGroupCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel

/-!
# Triviality from fibrewise power torsion-freeness
-/

@[expose] public section

section ProofImplementation

namespace JacobianVarieties.Picard.Proofs.PowerTorsionFree

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard
  NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj

with_weak_namespace _root_.AlgebraicGeometry.RelPicard.RepresentsRelSubPic
theorem eq_one_of_nsmul_pow_eq_one_of_forall_fibre_pow_torsionFree
    {C : Scheme.{0}} (c : C ⟶ Spec (CommRingCat.of ℤ))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℤ))) c)
    (D : RelativePic0Designation ℤ c)
    (hD : RepresentsRelSubPic c ε (algEquivZeroGroupCut c ε).toSubPicCondition D) (p : ℕ)
    (htors : ∀ (K : Type) [Field K] [CharP K p] [IsAlgClosed K] (k : ℕ),
      let := (algEquivZeroGroupCut c ε).commGroupObj
        (Opposite.op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℤ K)))))
      ∀ ξ : (relSubPicPresheaf c ε (algEquivZeroGroupCut c ε).toSubPicCondition).obj
          (Opposite.op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℤ K))))),
        ξ ^ (p ^ k) = 1 → ξ = 1)
    (K : Type) [Field K] [CharP K p] [IsAlgClosed K] (k : ℕ)
    (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap ℤ K))) D.toBase)
    (hx : hD.relativeGroupLaw.nsmul _ (p ^ k) x = hD.relativeGroupLaw.one _) :
    x = hD.relativeGroupLaw.one _ := by
  let t := Spec.map (CommRingCat.ofHom (algebraMap ℤ K))
  let _ := hD.relativeGroupLaw.pointGroup t
  let _ := (algEquivZeroGroupCut c ε).commGroupObj (Opposite.op (Over.mk t))
  let e := hD.pointMulEquiv t
  have hpow : x ^ (p ^ k) = (1 : SchemeHomOver t D.toBase) :=
    (hD.relativeGroupLaw.pointGroup_pow_eq_nsmul t x _).trans hx
  have hkill : e x ^ (p ^ k) = 1 := by rw [← map_pow, hpow, map_one]
  exact e.injective ((htors K k _ hkill).trans (map_one e).symm)
end JacobianVarieties.Picard.Proofs.PowerTorsionFree
end ProofImplementation
