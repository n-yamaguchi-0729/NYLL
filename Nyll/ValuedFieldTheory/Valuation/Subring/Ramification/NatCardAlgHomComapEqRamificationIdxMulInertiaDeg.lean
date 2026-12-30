/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Lemmas
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.Prime.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Subsemiring.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Equiv.Set
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Nonunits
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Ideal.Pointwise
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.RingTheory.Invariant.Galois
public import Mathlib.RingTheory.IsGaloisGroup.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.SimpleRing.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Ring.RingNF
public import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.CenterOverDVR
import Mathlib.GroupTheory.GroupAction.Quotient
import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.DVRAlgebraMapMemFinite
import Nyll.ValuedFieldTheory.Valuation.Subring.Ramification.SmulEqCardStabilizerEqRamificationIdxMulInertiaDeg
import StacksFrontier.RingTheory.DiscreteValuationRing.RamificationIndex

/-! # Counting embeddings which induce a prescribed valuation -/

@[expose] public section

open IsLocalRing
open scoped Pointwise

namespace ValuationSubring

open DVR (Over overAlgebra over_iff_comap_eq ne_top_of_over)

private theorem exists_over_extension {E N : Type*} [Field E] [Field N] [Algebra E N]
    (B : ValuationSubring E) : ∃ W : ValuationSubring N, Over ↥B W := by
  obtain ⟨W, hW, hlocal⟩ := IsLocalRing.exists_factor_valuationRing (algebraMap B N)
  let f : B →+* W := (algebraMap B N).codRestrict W hW
  let : IsLocalHom f := hlocal
  refine ⟨W, hW, fun b ↦ ?_⟩
  change ((f b : W) : N) ∈ W.nonunits ↔ b ∈ maximalIdeal B
  rw [W.coe_mem_nonunits_iff, ← Ideal.mem_comap, maximalIdeal_comap f]

private noncomputable abbrev ramificationInertiaProduct (C : Type*) [CommRing C] [IsLocalRing C]
    {N : Type*} [Field N] [Algebra C N] (W : ValuationSubring N) (hW : Over C W) : ℕ :=
  let : Algebra C W := overAlgebra W hW.mem
  (maximalIdeal W).ramificationIdx C * (maximalIdeal W).inertiaDeg C

private theorem over_algebraMap_isLocalHom {C N : Type*} [CommRing C] [IsLocalRing C]
    [Field N] [Algebra C N] (W : ValuationSubring N) (hW : Over C W) :
    let : Algebra C W := overAlgebra W hW.mem
    IsLocalHom (algebraMap C W) := by
  intro _
  refine ⟨fun c hu ↦ IsLocalRing.notMem_maximalIdeal.mp ?_⟩
  intro hc
  have hn : algebraMap C W c ∈ maximalIdeal W :=
    (W.coe_mem_nonunits_iff (a := algebraMap C W c)).mp ((hW.nonunit_iff c).mpr hc)
  exact (IsLocalRing.mem_maximalIdeal (algebraMap C W c)).mp hn hu

private theorem ramificationInertiaProduct_tower {C K E N : Type*} [CommRing C] [IsDomain C]
    [IsDiscreteValuationRing C] [Field K] [Field E] [Field N]
    [Algebra C K] [IsFractionRing C K] [Algebra C E] [Algebra C N]
    [Algebra K E] [Algebra E N] [IsScalarTower C K E] [IsScalarTower C E N]
    (B : ValuationSubring E) (W : ValuationSubring N)
    [IsDiscreteValuationRing B] [IsDiscreteValuationRing W]
    (hB : Over C B) (hW : Over C W) (hWB : Over ↥B W) :
    ramificationInertiaProduct C W hW = ramificationInertiaProduct C B hB *
      ramificationInertiaProduct ↥B W hWB := by
  let : Algebra C B := overAlgebra B hB.mem
  let : Algebra ↥B ↥W := overAlgebra W hWB.mem
  let : Algebra C W := overAlgebra W hW.mem
  let : IsScalarTower C B W := IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext
    (IsScalarTower.algebraMap_apply C E N c)
  let : FaithfulSMul C B := (faithfulSMul_iff_algebraMap_injective C B).mpr
    (DVR.algebraMap_overAlgebra_injective K B hB.mem)
  let : FaithfulSMul ↥B ↥W := (faithfulSMul_iff_algebraMap_injective B W).mpr
    (DVR.algebraMap_overAlgebra_injective E W hWB.mem)
  let : IsLocalHom (algebraMap C B) := over_algebraMap_isLocalHom B hB
  let : IsLocalHom (algebraMap ↥B ↥W) := over_algebraMap_isLocalHom W hWB
  let : FaithfulSMul C W := FaithfulSMul.trans C B W
  have : Module.IsTorsionFree C ↥W := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (FaithfulSMul.algebraMap_injective C W)
  have : (maximalIdeal B).LiesOver (maximalIdeal C) :=
    ⟨(IsLocalRing.maximalIdeal_comap (algebraMap C B)).symm⟩
  have : (maximalIdeal W).LiesOver (maximalIdeal B) :=
    ⟨(IsLocalRing.maximalIdeal_comap (algebraMap ↥B ↥W)).symm⟩
  have : (maximalIdeal W).LiesOver (maximalIdeal C) :=
    Ideal.LiesOver.trans _ (maximalIdeal B) _
  obtain ⟨he, hf⟩ := IsDiscreteValuationRing.ramificationIdx_and_inertiaDeg_tower C B W
  change (maximalIdeal W).ramificationIdx C * (maximalIdeal W).inertiaDeg C =
    ((maximalIdeal B).ramificationIdx C * (maximalIdeal B).inertiaDeg C) *
      ((maximalIdeal W).ramificationIdx B * (maximalIdeal W).inertiaDeg B)
  rw [he, hf]
  ring


private theorem comap_inv_smul {K E N : Type*} [Field K] [Field E] [Field N]
    [Algebra K E] [Algebra K N] [Algebra E N] [IsScalarTower K E N]
    (W : ValuationSubring N) (g : N ≃ₐ[K] N) :
    (g⁻¹ • W).comap (algebraMap E N) =
      W.comap (((g : N →ₐ[K] N).comp (IsScalarTower.toAlgHom K E N)).toRingHom) := by
  ext x
  exact ValuationSubring.mem_inv_pointwise_smul_iff

/-- The embeddings over the prescribed valuation form an orbit of the decomposition group. -/
private theorem card_embeddings_mul_decomposition {K E N : Type*} [Field K] [Field E] [Field N]
    [Algebra K E] [Algebra K N] [Algebra E N] [IsScalarTower K E N]
    [FiniteDimensional K N] [IsGalois K N]
    (B : ValuationSubring E) [IsDiscreteValuationRing B] (W : ValuationSubring N) (hW : Over ↥B W) :
    Nat.card {τ : E →ₐ[K] N // W.comap τ.toRingHom = B} *
      Nat.card (W.decompositionSubgroup E) = Nat.card (W.decompositionSubgroup K) := by
  let : FiniteDimensional E N := Module.Finite.of_restrictScalars_finite K E N
  let : IsGalois E N := IsGalois.tower_top_of_isGalois K E N
  let D := W.decompositionSubgroup K
  let i := IsScalarTower.toAlgHom K E N
  let : MulAction D (E →ₐ[K] N) :=
    { smul := fun g τ ↦ (g.val : N →ₐ[K] N).comp τ
      one_smul := fun τ ↦ by ext; rfl
      mul_smul := fun g h τ ↦ by ext; rfl }
  have hFiber : MulAction.orbit D i = {τ : E →ₐ[K] N | W.comap τ.toRingHom = B} := by
    ext τ
    constructor
    · rintro ⟨g, rfl⟩
      change W.comap (((g.val : N →ₐ[K] N).comp i).toRingHom) = B
      have hg : (g.val : N ≃ₐ[K] N)⁻¹ • W = W := (g⁻¹ : D).property
      rw [← comap_inv_smul, hg]
      exact (over_iff_comap_eq B W).mp hW
    · intro hτ
      let φ := AlgHom.liftNormal τ N
      let g := AlgEquiv.ofBijective φ (AlgHom.normal_bijective K N N φ)
      have hg : (g : N →ₐ[K] N).comp i = τ :=
        AlgHom.ext (AlgHom.liftNormal_commutes τ N)
      have hOver : Over ↥B (g⁻¹ • W) := (over_iff_comap_eq B _).mpr (by
        rw [comap_inv_smul, hg]
        exact hτ)
      obtain ⟨h, hh⟩ :=
        (W.exists_smul_eq_and_card_stabilizer_eq_ramificationIdx_mul_inertiaDeg E
          hW.mem hW.nonunit_iff).1 _ hOver.mem hOver.nonunit_iff
      have hfix : h.restrictScalars K * g⁻¹ ∈ D := by
        change (h.restrictScalars K * g⁻¹) • W = W
        exact (mul_smul (h.restrictScalars K) g⁻¹ W).trans hh
      have hfix' : g * (h.restrictScalars K)⁻¹ ∈ D := by
        simpa only [mul_inv_rev, inv_inv] using D.inv_mem hfix
      refine ⟨⟨_, hfix'⟩, ?_⟩
      ext x
      change g (h.symm (algebraMap E N x)) = τ x
      rw [AlgEquiv.commutes]
      exact AlgHom.congr_fun hg x
  let stabilizerEquiv : MulAction.stabilizer D i ≃ W.decompositionSubgroup E :=
    { toFun := fun g ↦ ⟨AlgEquiv.ofCommutes (e := g.val.val.toRingEquiv)
        (AlgHom.congr_fun (MulAction.mem_stabilizer_iff.mp g.property)), g.val.property⟩
      invFun := fun h ↦ ⟨⟨h.val.restrictScalars K, h.property⟩,
        MulAction.mem_stabilizer_iff.mpr (AlgHom.ext h.val.commutes)⟩
      left_inv := fun g ↦ Subtype.ext (Subtype.ext (by ext; rfl))
      right_inv := fun h ↦ Subtype.ext (by ext; rfl) }
  rw [← Nat.card_prod]
  exact Nat.card_congr (((Equiv.subtypeEquivRight
    (Set.ext_iff.mp hFiber.symm)).prodCongr stabilizerEquiv.symm).trans
    (MulAction.orbitProdStabilizerEquivGroup D i))


private theorem card_embeddings_of_galois {C K E N : Type*} [CommRing C] [IsDomain C]
    [IsDiscreteValuationRing C] [Field K] [Field E] [Field N]
    [Algebra C K] [IsFractionRing C K] [Algebra C E] [Algebra C N]
    [Algebra K E] [Algebra K N] [Algebra E N] [IsScalarTower C K E] [IsScalarTower C K N]
    [IsScalarTower C E N] [IsScalarTower K E N]
    [FiniteDimensional K E] [Algebra.IsSeparable K E] [FiniteDimensional K N] [IsGalois K N]
    (B : ValuationSubring E) (hB : Over C B) (V : ValuationSubring N) (hV : Over C V) :
    Nat.card {τ : E →ₐ[K] N // V.comap τ.toRingHom = B} = ramificationInertiaProduct C B hB := by
  obtain ⟨W, hWB⟩ := exists_over_extension (N := N) B
  let j (c : C) : B := ⟨algebraMap C E c, hB.mem c⟩
  have hj (c : C) : algebraMap B N (j c) = algebraMap C N c :=
    (IsScalarTower.algebraMap_apply C E N c).symm
  have hW : Over C W :=
    ⟨fun c ↦ hj c ▸ hWB.mem (j c), fun c ↦ by
      rw [← hj, hWB.nonunit_iff, ← B.coe_mem_nonunits_iff]
      exact hB.nonunit_iff c⟩
  obtain ⟨g, hg⟩ :=
    (V.exists_smul_eq_and_card_stabilizer_eq_ramificationIdx_mul_inertiaDeg K
      hV.mem hV.nonunit_iff).1 W hW.mem hW.nonunit_iff
  have hGW : V.comap g.toRingHom = W := by
    ext x
    change g x ∈ V ↔ x ∈ W
    rw [← hg]
    exact ValuationSubring.smul_mem_pointwise_smul_iff
  let e : (E →ₐ[K] N) ≃ (E →ₐ[K] N) :=
    { toFun := fun τ ↦ (g : N →ₐ[K] N).comp τ
      invFun := fun τ ↦ (g.symm : N →ₐ[K] N).comp τ
      left_inv := fun _ ↦ AlgHom.ext fun _ ↦ g.symm_apply_apply _
      right_inv := fun _ ↦ AlgHom.ext fun _ ↦ g.apply_symm_apply _ }
  have hcard : Nat.card {τ : E →ₐ[K] N // W.comap τ.toRingHom = B} =
      Nat.card {τ : E →ₐ[K] N // V.comap τ.toRingHom = B} :=
    Nat.card_congr (e.subtypeEquiv fun τ ↦ by
      change W.comap τ.toRingHom = B ↔ V.comap (g.toRingHom.comp τ.toRingHom) = B
      rw [← ValuationSubring.comap_comap, hGW])
  let : IsDiscreteValuationRing B := B.isDiscreteValuationRing_of_algebraMap_mem_of_finite
    (K := K) hB.mem (ne_top_of_over K B hB)
  let : IsDiscreteValuationRing W := W.isDiscreteValuationRing_of_algebraMap_mem_of_finite
    (K := K) hW.mem (ne_top_of_over K W hW)
  let : FiniteDimensional E N := Module.Finite.of_restrictScalars_finite K E N
  let : IsGalois E N := IsGalois.tower_top_of_isGalois K E N
  have hC : Nat.card (W.decompositionSubgroup K) = ramificationInertiaProduct C W hW :=
    (W.exists_smul_eq_and_card_stabilizer_eq_ramificationIdx_mul_inertiaDeg K
      hW.mem hW.nonunit_iff).2
  have hE : Nat.card (W.decompositionSubgroup E) = ramificationInertiaProduct ↥B W hWB :=
    (W.exists_smul_eq_and_card_stabilizer_eq_ramificationIdx_mul_inertiaDeg E
      hWB.mem hWB.nonunit_iff).2
  have hcount := card_embeddings_mul_decomposition (K := K) B W hWB
  rw [hcard, hC, ramificationInertiaProduct_tower (K := K) B W hB hW hWB, ← hE] at hcount
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hcount


/-- The embeddings inducing the prescribed valuation are counted by the ramification index
multiplied by the full residue degree. -/
theorem natCard_algHom_comap_eq_ramificationIdx_mul_inertiaDeg
    {C : Type*} [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
    (K : Type*) [Field K] [Algebra C K] [IsFractionRing C K]
    {L : Type*} [Field L] [IsAlgClosed L] [Algebra C L] [Algebra K L] [IsScalarTower C K L]
      [Algebra.IsAlgebraic K L]
    (A : ValuationSubring L) (hCA : ∀ c : C, algebraMap C L c ∈ A)
    (hCAmax : ∀ c : C, (⟨algebraMap C L c, hCA c⟩ : ↥A) ∈ maximalIdeal ↥A ↔ c ∈ maximalIdeal C)
    (κ : Type*) [Field κ] [Algebra K κ] [Algebra C κ] [IsScalarTower C K κ] [FiniteDimensional K κ]
      [Algebra.IsSeparable K κ]
    (B : ValuationSubring κ) (hCB : ∀ c : C, algebraMap C κ c ∈ B)
    (hCBmax : ∀ c : C, (⟨algebraMap C κ c, hCB c⟩ : ↥B) ∈ maximalIdeal ↥B ↔ c ∈ maximalIdeal C) :
    Finite {σ : κ →ₐ[K] L // A.comap (σ : κ →+* L) = B} ∧
    Nat.card {σ : κ →ₐ[K] L // A.comap (σ : κ →+* L) = B} =
      (letI : Algebra C ↥B := ((algebraMap C κ).codRestrict B hCB).toAlgebra
       (maximalIdeal ↥B).ramificationIdx C * (maximalIdeal ↥B).inertiaDeg C) := by
  classical
  refine ⟨inferInstance, ?_⟩
  have hA : Over C A := ⟨hCA, fun c ↦ A.coe_mem_nonunits_iff.trans (hCAmax c)⟩
  have hB : Over C B := ⟨hCB, fun c ↦ B.coe_mem_nonunits_iff.trans (hCBmax c)⟩
  let : IsAlgClosure K L := (isAlgClosure_iff K L).mpr ⟨inferInstance, inferInstance⟩
  let N := IntermediateField.normalClosure K κ L
  let : IsGalois K N := IsGalois.mk
  let transport := normalClosure.algHomEquiv K κ L
  let ι := transport.symm (IsAlgClosed.lift : κ →ₐ[K] L)
  let : Algebra κ N := ι.toRingHom.toAlgebra
  let : IsScalarTower K κ N := IsScalarTower.of_algebraMap_eq fun k ↦ (ι.commutes k).symm
  let : IsScalarTower C κ N := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap C N c = ι (algebraMap C κ c)
    rw [IsScalarTower.algebraMap_apply C K N, IsScalarTower.algebraMap_apply C K κ, AlgHom.commutes]
  let v := (IntermediateField.normalClosure K κ L).val
  let V := A.comap v.toRingHom
  have hV : Over C V := hA.comap v.toRingHom fun _ ↦ rfl
  have hCard := card_embeddings_of_galois (K := K) B hB V hV
  let e : {τ : κ →ₐ[K] N // V.comap τ.toRingHom = B} ≃
      {τ : κ →ₐ[K] L // A.comap τ.toRingHom = B} :=
    transport.subtypeEquiv fun τ ↦ by
      change V.comap τ.toRingHom = B ↔ A.comap (v.toRingHom.comp τ.toRingHom) = B
      rw [← ValuationSubring.comap_comap]
  exact (Nat.card_congr e).symm.trans hCard


end ValuationSubring
