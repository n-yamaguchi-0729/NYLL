/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.HenselianConstantQuotient
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.PerfectInvariantConstantCharacter
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.ValuationPointReduction

/-!
# Lifting a constant quotient from geometric special-fibre labels

For a Henselian local base with perfect residue field, invariant labels
give an actual bialgebra map from constant functions. On a generic point
its value is the label of the point's valuation reduction.
-/

@[expose] public section

noncomputable section

open WithConv IsLocalRing
open scoped TensorProduct FiniteGroupFunctions

namespace HopfAlgebra

universe u

variable {R H G : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H] [Module.Finite R H]
variable [Fintype G] [Group G]

private local instance constantFunctionsCoalgebraStruct (S : Type u) [CommRing S] :
    CoalgebraStruct S (G → S) := (FiniteGroupFunctions.instBialgebra S G).toCoalgebraStruct

section Residue

variable [HenselianLocalRing R] [PerfectField (ResidueField R)]
variable {L : Type u} [Field L] [Algebra R L] [Algebra (ResidueField R) L]
variable [IsScalarTower R (ResidueField R) L] [IsSepClosed L] [IsGalois (ResidueField R) L]

local notation "k" => ResidueField R

/-- A character constant on Galois orbits of geometric special points
lifts over the given Henselian base, even for nonétale finite kernels. -/
theorem exists_henselianConstantQuotient_of_invariant (χ : WithConv (H →ₐ[R] L) →* G)
    (hχ : ∀ (σ : L ≃ₐ[k] L) (x : H →ₐ[R] L),
      χ (toConv ((σ.restrictScalars R).toAlgHom.comp x)) = χ (toConv x)) :
    ∃ q : (G → R) →ₐc[R] H, ∀ (x : WithConv (H →ₐ[R] L)) (a : G → R),
      x (q a) = algebraMap R L (a (χ x)) := by
  let e := scalarExtensionPointsEquiv R k H L
  let ψ := χ.comp e.toMonoidHom
  have hψ (σ : L ≃ₐ[k] L) (x : (k ⊗[R] H) →ₐ[k] L) :
      ψ (toConv (σ.toAlgHom.comp x)) = ψ (toConv x) := by
    have h : e (toConv (σ.toAlgHom.comp x)) =
        toConv ((σ.restrictScalars R).toAlgHom.comp (e (toConv x)).ofConv) := by
      apply WithConv.ext
      exact AlgHom.ext fun _ => rfl
    exact (congrArg χ h).trans (hχ σ (e (toConv x)).ofConv)
  obtain ⟨s, hs⟩ := SchemeTheory.InvariantPointDescent.exists_perfect_bialgebraPullback ψ hψ
  obtain ⟨q, hq⟩ := HenselianConstantQuotient.exists_bialgHom_lift_of_baseChange
    (maximalIdeal R) s
  refine ⟨q, fun x a => ?_⟩
  obtain ⟨z, rfl⟩ := e.surjective x
  change z (1 ⊗ₜ[R] q a) = algebraMap R L (a (χ (e z)))
  refine (congrArg z.ofConv (hq a)).trans ?_
  exact (hs (HenselianConstantQuotient.functionReduction (maximalIdeal R) a) z).trans
    (IsScalarTower.algebraMap_apply R k L (a (χ (e z)))).symm

end Residue

variable {Ω : Type u} [Field Ω] (V : ValuationSubring Ω)
variable [Algebra R Ω] [Algebra R V] [IsScalarTower R V Ω]
variable [Algebra R (ResidueField V)] [IsScalarTower R V (ResidueField V)]

local notation "κ" => ResidueField V

omit [Fintype G] in
/-- Specialization of a label determines the generic label, since
idempotents with the same residue coincide in the valuation ring. -/
theorem constantQuotient_generic_eq_reduction [Finite G] (χ : WithConv (H →ₐ[R] κ) →* G)
    (q : (G → R) →ₐ[R] H)
    (hq : ∀ (x : WithConv (H →ₐ[R] κ)) (a : G → R), x (q a) = algebraMap R κ (a (χ x)))
    (x : WithConv (H →ₐ[R] Ω)) :
    x.ofConv.comp q =
      FiniteGroupFunctions.evalHom (S := Ω) R G (χ (valuationPointReduction V x)) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let y := valuationPointReduction V x
  let t := SchemeTheory.integralPointLift R V Ω H x.ofConv
  let f := t.comp q
  let g := FiniteGroupFunctions.evalHom (S := V) R G (χ y)
  have hfg : f = g := by
    apply AlgHom.toLinearMap_injective
    apply (Pi.basisFun R G).ext
    intro a
    rw [Pi.basisFun_apply]
    let b : G → R := Pi.single a 1
    have hb : IsIdempotentElem b :=
      (CompleteOrthogonalIdempotents.single (fun _ : G => R)).idem a
    change f b = g b
    apply IsIdempotentElem.eq_of_quotient_eq_of_le_jacobson (maximalIdeal V)
      (maximalIdeal_le_jacobson ⊥) (hb.map f) (hb.map g)
    exact (hq y b).trans (IsScalarTower.algebraMap_apply R V κ (b (χ y)))
  apply AlgHom.ext
  intro a
  have ha : t (q a) = algebraMap R V (a (χ y)) := AlgHom.congr_fun hfg a
  change x (q a) = algebraMap R Ω (a (χ y))
  rw [← SchemeTheory.integralPointLift_evaluation R V Ω H x.ofConv (q a), ha,
    ← IsScalarTower.algebraMap_apply R V Ω]

end HopfAlgebra
