/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.RepresentationTheory.Intertwining
public import Nyll.JannsenWingberg.Arithmetic.FixedUniformizerLayers
import Mathlib.Algebra.Module.ZMod

/-! # Prime-field representations on successive valuation layers -/

public section

namespace LocalFieldTheory

open scoped ValuativeRel

private def zmodRepresentation {G M : Type*} [Monoid G] [AddCommGroup M] (p : ℕ)
    [Module (ZMod p) M] [DistribMulAction G M] : Representation (ZMod p) G M := by
  let : SMulCommClass G (ZMod p) M :=
    ⟨fun g a x => ZMod.map_smul (DistribMulAction.toAddMonoidEnd G M g) a x⟩
  exact Representation.ofDistribMulAction (ZMod p) G M

private theorem nsmul_eq_zero_of_residue_equiv {A F : Type*} [AddCommGroup A] [Field F]
    (p : ℕ) [CharP F p] (e : A ≃+ F) (x : A) : p • x = 0 := by
  apply e.injective
  rw [map_nsmul, map_zero, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

variable (K L : Type*) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
  [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
  [IsIntegralClosure 𝒪[L] 𝒪[K] L] (p : ℕ) [CharP 𝓀[L] p]

/-- The additive group of a successive maximal-ideal quotient has its canonical prime-field
module structure. -/
@[instance_reducible]
noncomputable def maximalIdealPowSuccQuotZModModule (n : ℕ) :
    Module (ZMod p) (MaximalIdealPowSuccQuot L n) :=
  AddCommGroup.zmodModule
    (nsmul_eq_zero_of_residue_equiv p (chosenResidueAddEquivMaximalIdealPowSuccQuot L n).symm)

/-- The additive form of a successive principal-unit quotient has its canonical prime-field
module structure in positive degree. -/
@[instance_reducible]
noncomputable def principalUnitsSuccQuotZModModule (n : ℕ) (hn : 1 ≤ n) :
    Module (ZMod p) (Additive (PrincipalUnitsSuccQuot L n)) :=
  AddCommGroup.zmodModule
    (nsmul_eq_zero_of_residue_equiv p (principalUnitsSuccQuotAddEquivResidue L n hn))

/-- The actual Galois action on the residue field as a prime-field representation. -/
noncomputable def residueZModRepresentation :
    letI := ZMod.algebra 𝓀[L] p
    Representation (ZMod p) Gal(L/K) 𝓀[L] := by
  letI := ZMod.algebra 𝓀[L] p
  letI : MulSemiringAction Gal(L/K) 𝓀[L] := MulSemiringAction.compHom _
    (galoisGroupResidueAlgEquivHomOfIsIntegralClosure K L)
  exact zmodRepresentation p

/-- The actual Galois action on a successive maximal-ideal quotient over the prime field. -/
noncomputable def maximalIdealPowSuccQuotZModRepresentation (n : ℕ) :
    letI := maximalIdealPowSuccQuotZModModule L p n
    Representation (ZMod p) Gal(L/K) (MaximalIdealPowSuccQuot L n) := by
  letI := maximalIdealPowSuccQuotZModModule L p n
  letI := galoisGroupMaximalIdealPowSuccQuotDistribMulActionOfIsIntegralClosure K L n
  exact zmodRepresentation p

/-- The actual Galois action on a successive principal-unit quotient over the prime field. -/
noncomputable def principalUnitsSuccQuotZModRepresentation (n : ℕ) (hn : 1 ≤ n) :
    letI := principalUnitsSuccQuotZModModule L p n hn
    Representation (ZMod p) Gal(L/K) (Additive (PrincipalUnitsSuccQuot L n)) := by
  letI := principalUnitsSuccQuotZModModule L p n hn
  letI := galoisGroupPrincipalUnitsSuccQuotAddDistribMulActionOfIsIntegralClosure K L n
  exact zmodRepresentation p

/-- The prime-field residue representation acts by the induced field automorphism. -/
theorem residueZModRepresentation_apply (σ : Gal(L/K)) (x : 𝓀[L]) :
    letI := ZMod.algebra 𝓀[L] p
    residueZModRepresentation K L p σ x =
      galoisGroupResidueAlgEquivHomOfIsIntegralClosure K L σ x := by
  rfl

/-- The prime-field maximal-ideal layer representation acts by conjugation on representatives. -/
theorem maximalIdealPowSuccQuotZModRepresentation_apply (n : ℕ) (σ : Gal(L/K))
    (x : MaximalIdealPowSuccQuot L n) :
    letI := maximalIdealPowSuccQuotZModModule L p n
    maximalIdealPowSuccQuotZModRepresentation K L p n σ x =
      galoisGroupMaximalIdealPowSuccQuotMapEquivOfIsIntegralClosure K L n σ x := by
  rfl

/-- The prime-field principal-unit layer representation acts by conjugation on representatives. -/
theorem principalUnitsSuccQuotZModRepresentation_apply (n : ℕ) (hn : 1 ≤ n)
    (σ : Gal(L/K)) (x : Additive (PrincipalUnitsSuccQuot L n)) :
    letI := principalUnitsSuccQuotZModModule L p n hn
    letI := galoisGroupPrincipalUnitsSuccQuotAddDistribMulActionOfIsIntegralClosure K L n
    principalUnitsSuccQuotZModRepresentation K L p n hn σ x = σ • x := by
  rfl

/-- The comparison given by adding one identifies the ideal layer with the
principal-unit layer as representations of the whole Galois group. -/
noncomputable def maximalIdealPowSuccQuotPrincipalUnitsRepresentationEquiv
    (n : ℕ) (hn : 1 ≤ n) :
    letI := maximalIdealPowSuccQuotZModModule L p n
    letI := principalUnitsSuccQuotZModModule L p n hn
    Representation.Equiv (maximalIdealPowSuccQuotZModRepresentation K L p n)
      (principalUnitsSuccQuotZModRepresentation K L p n hn) := by
  letI := maximalIdealPowSuccQuotZModModule L p n
  letI := principalUnitsSuccQuotZModModule L p n hn
  letI := galoisGroupMaximalIdealPowSuccQuotDistribMulActionOfIsIntegralClosure K L n
  letI := galoisGroupPrincipalUnitsSuccQuotAddDistribMulActionOfIsIntegralClosure K L n
  let e := maximalIdealPowSuccQuotAddEquivPrincipalUnitsSuccQuot L n hn
  let f := e.toAddMonoidHom.toZModLinearMap p
  refine Representation.Equiv.mk (LinearEquiv.ofBijective f e.bijective)
    (fun σ => LinearMap.ext fun x => ?_)
  change e (σ • x) = σ • e x
  exact (maximalIdealPowSuccQuotAddEquivPrincipalUnitsSuccQuot_galoisGroup_of_isIntegralClosure
    K L n hn σ x).symm

/-- Uniformizer coordinates identify the two prime-field representations when restricted to
a subgroup fixing that uniformizer. -/
noncomputable def maximalIdealPowSuccQuotResidueRepresentationEquiv (n : ℕ)
    (H : Subgroup Gal(L/K)) (ϖ : 𝒪[L]) (hϖ : Irreducible ϖ)
    (hH : ∀ σ : H, galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ.val ϖ = ϖ) :
    letI := ZMod.algebra 𝓀[L] p
    letI := maximalIdealPowSuccQuotZModModule L p n
    Representation.Equiv ((residueZModRepresentation K L p).comp H.subtype)
      ((maximalIdealPowSuccQuotZModRepresentation K L p n).comp H.subtype) := by
  letI := ZMod.algebra 𝓀[L] p
  letI := maximalIdealPowSuccQuotZModModule L p n
  let e := residueAddEquivMaximalIdealPowSuccQuotOfIrreducible L ϖ hϖ n
  let f := e.toAddMonoidHom.toZModLinearMap p
  refine Representation.Equiv.mk (LinearEquiv.ofBijective f e.bijective)
    (fun σ => LinearMap.ext fun x => ?_)
  change e (galoisGroupResidueFieldEquivOfIsIntegralClosure K L σ.val x) =
    galoisGroupMaximalIdealPowSuccQuotMapEquivOfIsIntegralClosure K L n σ.val (e x)
  exact (residueAddEquivMaximalIdealPowSuccQuot_galois_of_fixed_uniformizer
    K L ϖ hϖ n σ.val (hH σ) x).symm

/-- At positive depth, uniformizer coordinates identify the residue representation with the
principal-unit layer on a subgroup fixing that uniformizer. -/
noncomputable def principalUnitsSuccQuotResidueRepresentationEquiv (n : ℕ) (hn : 1 ≤ n)
    (H : Subgroup Gal(L/K)) (ϖ : 𝒪[L]) (hϖ : Irreducible ϖ)
    (hH : ∀ σ : H, galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ.val ϖ = ϖ) :
    letI := ZMod.algebra 𝓀[L] p
    letI := principalUnitsSuccQuotZModModule L p n hn
    Representation.Equiv ((residueZModRepresentation K L p).comp H.subtype)
      ((principalUnitsSuccQuotZModRepresentation K L p n hn).comp H.subtype) := by
  letI := ZMod.algebra 𝓀[L] p
  letI := principalUnitsSuccQuotZModModule L p n hn
  letI := galoisGroupPrincipalUnitsSuccQuotAddDistribMulActionOfIsIntegralClosure K L n
  let e := (principalUnitsSuccQuotAddEquivResidueOfIrreducible L ϖ hϖ n hn).symm
  let f := e.toAddMonoidHom.toZModLinearMap p
  refine Representation.Equiv.mk (LinearEquiv.ofBijective f e.bijective)
    (fun σ => LinearMap.ext fun x => ?_)
  change e (galoisGroupResidueFieldEquivOfIsIntegralClosure K L σ.val x) = σ.val • e x
  exact (principalUnitsSuccQuotResidue_galois_of_fixed_uniformizer
    K L ϖ hϖ n hn σ.val (hH σ) x).symm

end LocalFieldTheory
