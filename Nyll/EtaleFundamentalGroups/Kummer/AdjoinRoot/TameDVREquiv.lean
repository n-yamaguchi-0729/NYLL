/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Ramification.TameDVR
public import Nyll.SchemeTheory.RingTheory.Ramification.LocalRingResidueCharacteristicTransport
public import Nyll.EtaleFundamentalGroups.Normalization.IntegralClosure.BaseRingEquiv
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.NumberTheory.RamificationInertia.Ramification
import Nyll.SchemeTheory.Normalization.SemilinearNormalizationIndex

/-!
# Tameness under compatible changes of DVR and ambient field

Both the integral closure and its prime residue maps are transported by
the actual ring equivalences. The ramification-index comparison uses the
images of the specified ideals under the compatible square of ring
equivalences (Stacks Project, tag `09F5`).
The characteristic-zero alternative in Stacks Project, Definition
15.113.7 (tag `09E9`) is preserved as well.
-/

@[expose] public section

noncomputable section

namespace SchemeTheory

universe uR uS uT uU

private theorem primeTame_of_compatibleEquiv
    {R : Type uR} {S : Type uS} {T : Type uT} {U : Type uU}
    [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    [Algebra R T] [Algebra S U]
    (eBase : R ≃+* S) (eTarget : T ≃+* U)
    (h : eTarget.toRingHom.comp (algebraMap R T) =
      (algebraMap S U).comp eBase.toRingHom)
    (Q' : Ideal U) [Q'.IsPrime] :
    let Q := Q'.comap eTarget.toRingHom
    let : Algebra (Q.under R).ResidueField Q.ResidueField :=
      (Ideal.ResidueField.map (Q.under R) Q (algebraMap R T) rfl).toAlgebra
    let : Algebra (Q'.under S).ResidueField Q'.ResidueField :=
      (Ideal.ResidueField.map (Q'.under S) Q' (algebraMap S U) rfl).toAlgebra
    Algebra.IsSeparable (Q.under R).ResidueField Q.ResidueField ∧
        IsUnit ((sSup {n : ℕ | (Q.under R).map (algebraMap R T) ≤ Q ^ n} : ℕ) :
           (Q.under R).ResidueField) →
      Algebra.IsSeparable (Q'.under S).ResidueField Q'.ResidueField ∧
        IsUnit ((sSup {n : ℕ | (Q'.under S).map (algebraMap S U) ≤ Q' ^ n} : ℕ) :
           (Q'.under S).ResidueField) := by
  intro Q hOldAlgebra hNewAlgebra htame
  let p := Q.under R
  let p' := Q'.under S
  have hp : p = p'.comap eBase.toRingHom := by
    change Q'.comap (eTarget.toRingHom.comp (algebraMap R T)) =
      Q'.comap ((algebraMap S U).comp eBase.toRingHom)
    rw [h]
  let eP : p.ResidueField ≃+* p'.ResidueField :=
    Ideal.residueFieldRingEquiv p p' eBase hp
  let eQ : Q.ResidueField ≃+* Q'.ResidueField :=
    Ideal.residueFieldRingEquiv Q Q' eTarget rfl
  have heP (r : R) : eP (algebraMap R p.ResidueField r) =
      algebraMap S p'.ResidueField (eBase r) :=
    Ideal.ResidueField.map_algebraMap p p' eBase.toRingHom hp r
  have heQ (t : T) : eQ (algebraMap T Q.ResidueField t) =
      algebraMap U Q'.ResidueField (eTarget t) :=
    Ideal.ResidueField.map_algebraMap Q Q' eTarget.toRingHom rfl t
  have hresidue :
      (algebraMap p'.ResidueField Q'.ResidueField).comp eP.toRingHom =
        eQ.toRingHom.comp (algebraMap p.ResidueField Q.ResidueField) := by
    apply Ideal.ResidueField.ringHom_ext
    apply RingHom.ext
    intro r
    change Ideal.ResidueField.map p' Q' (algebraMap S U) rfl
        (eP (algebraMap R p.ResidueField r)) =
      eQ (Ideal.ResidueField.map p Q (algebraMap R T) rfl
        (algebraMap R p.ResidueField r))
    rw [heP, Ideal.ResidueField.map_algebraMap,
      Ideal.ResidueField.map_algebraMap, heQ]
    exact congrArg (algebraMap U Q'.ResidueField) (DFunLike.congr_fun h r).symm
  have hseparable : Algebra.IsSeparable p.ResidueField Q.ResidueField := htame.1
  refine ⟨Algebra.IsSeparable.of_equiv_equiv eP eQ hresidue, ?_⟩
  have hindex := sSup_pow_map_equiv eBase eTarget h.symm p Q
  have hbase : p.map eBase.toRingHom = p' := by
    erw [hp, Ideal.map_comap_of_surjective _ eBase.surjective]
  have htarget : Q.map eTarget.toRingHom = Q' :=
    Ideal.map_comap_of_surjective _ eTarget.surjective _
  erw [hbase, htarget] at hindex
  erw [← hindex]
  simpa only [map_natCast] using htame.2.map eP.toRingHom

/-- Simultaneously replacing a DVR and its ambient field by compatible
isomorphic rings preserves tameness. The equivalence of the literal
integral closures and all residue-field comparisons are constructed here. -/
theorem isTamelyRamifiedOverDVR_of_compatible_ringEquiv
    {R : Type uR} {S : Type uS} {L : Type uT} {M : Type uU}
    [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [IsDiscreteValuationRing R] [IsDiscreteValuationRing S]
    [Field L] [Field M] [Algebra R L] [Algebra S M]
    (eBase : R ≃+* S) (eField : L ≃+* M)
    (h : eField.toRingHom.comp (algebraMap R L) =
      (algebraMap S M).comp eBase.toRingHom)
    (htame : IsTamelyRamifiedOverDVR R L) : IsTamelyRamifiedOverDVR S M := by
  rcases htame with hzero | hprimes
  · have : CharP (IsLocalRing.ResidueField R) 0 := ringChar.of_eq hzero
    have : CharP (IsLocalRing.ResidueField S) 0 :=
      residueField_charP_of_ringEquiv eBase 0
    exact Or.inl (ringChar.eq (IsLocalRing.ResidueField S) 0)
  · let : Algebra R (integralClosure S M) :=
      EtaleFundamentalGroups.integralClosureBaseRingAlgebra eBase
    let e : integralClosure R L ≃ₐ[R] integralClosure S M :=
      EtaleFundamentalGroups.integralClosureAlgEquivOfBaseAndAmbientEquiv eBase eField h
    have hclosure : e.toRingHom.comp (algebraMap R (integralClosure R L)) =
        (algebraMap S (integralClosure S M)).comp eBase.toRingHom :=
      e.toAlgHom.comp_algebraMap
    apply Or.inr
    intro Q' hQ' hResidueAlgebra
    let Q : Ideal (integralClosure R L) := Q'.comap e.toRingEquiv.toRingHom
    have : Q.IsMaximal := Ideal.comap_isMaximal_of_surjective
      e.toRingEquiv.toRingHom e.surjective
    exact primeTame_of_compatibleEquiv eBase e.toRingEquiv hclosure Q' (hprimes Q)

end SchemeTheory
