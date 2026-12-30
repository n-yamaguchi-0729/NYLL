module

public import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.EqValuationSubringAtPrime

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.Algebra.Module.LinearMap.End
public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.DVRFiniteLocallyPrincipalOverring
public import Nyll.SchemeTheory.RingTheory.Localization.InertiaDegree
import Mathlib.Algebra.GroupWithZero.Action.Regular
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.RamificationInertia.Basic
import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.CenterOverDVR
import StacksFrontier.RingTheory.DedekindDomain.TFAE
import StacksFrontier.RingTheory.Length.FiniteModification

/-! # Length as a sum over branches of a local curve

Use the order formula for a finite modification on a locally principal overring.
The branches are indexed by its maximal spectrum. Their residue degrees and orders
are computed before passing to valuation subrings of the common fraction field.
-/

public section

open IsLocalRing IsDedekindDomain

namespace LocalCurveBranches

section Modification

variable {D S : Type*} [CommRing D] [IsDomain D] [IsNoetherianRing D] [IsLocalRing D]
  [Ring.KrullDimLE 1 D] [CommRing S] [IsDomain S] [Algebra D S] [Module.Finite D S]

omit [IsDomain D] [IsDomain S] in
private theorem conductor (L : Type*) [Field L] [Algebra D L] [IsFractionRing D L]
    [Algebra S L] [IsScalarTower D S L] [IsFractionRing S L] :
    ∃ n : ℕ, maximalIdeal D ^ n • (⊤ : Submodule D S) ≤
      LinearMap.range (Algebra.linearMap D S) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := D) (M := S)
  let i := IsScalarTower.toAlgHom D S L
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors D) s i
  have rad : maximalIdeal D ≤ (Ideal.span {(d : D)}).radical := by
    rw [Ideal.radical_eq_sInf, le_sInf_iff]
    rintro P ⟨hP, hp⟩
    exact (Stacks.Length.eq_maximalIdeal_of_mem_of_isPrime P d.property
      (hP (Ideal.mem_span_singleton_self _))).ge
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg rad (IsNoetherian.noetherian _)
  refine ⟨n, ?_⟩
  rw [← hs, Submodule.smul_le]
  intro x hx y hy
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp (hn hx)
  rw [mul_comm, mul_smul]
  apply Submodule.smul_mem
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, ha⟩ := hd z hz
    refine ⟨a, IsFractionRing.injective S L ?_⟩
    change i (algebraMap D S a) = i ((d : D) • z)
    rw [map_smul, i.commutes]
    exact ha
  | zero => rw [smul_zero]; exact zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [smul_add]; exact add_mem h₁ h₂
  | smul c z _ h => rw [smul_comm]; exact Submodule.smul_mem _ c h

omit [IsDomain D] [Ring.KrullDimLE 1 D] [Module.Finite D S] in
private theorem maximalNotAssociated (j : Function.Injective (algebraMap D S))
    (x : D) (hx : x ∈ maximalIdeal D) (hx0 : x ≠ 0) :
    ¬ IsAssociatedPrime (maximalIdeal D) S := by
  intro ass
  obtain ⟨prime, y, ann⟩ := isAssociatedPrime_iff.mp ass
  have vanish : x • y = 0 :=
    (Submodule.mem_bot D).mp (Submodule.mem_colon_singleton.mp (ann ▸ hx))
  rw [Algebra.smul_def, mul_eq_zero] at vanish
  have zero : y = 0 := vanish.resolve_left ((map_ne_zero_iff _ j).mpr hx0)
  apply prime.one_notMem
  rw [ann, zero]
  exact Submodule.mem_colon_singleton.mpr (by rw [smul_zero]; exact zero_mem _)

end Modification

section Normalization

variable {D : Type*} [CommRing D] [IsDomain D] [IsLocalRing D] [IsNoetherianRing D]
    {L : Type*} [Field L] [Algebra D L]

omit [IsDomain D] [IsLocalRing D] in
private theorem normalModel (S : Subalgebra D L) [Module.Finite D S]
    (gen : ∀ q : Ideal S, q.IsMaximal → ∃ t ∈ q, ∀ x ∈ q, ∃ s ∉ q, ∃ y : S, s * x = t * y) :
    IsDedekindDomain S := by
  let : IsNoetherianRing S := IsNoetherianRing.of_finite D S
  refine Stacks.isDedekindDomain_iff_isDiscreteValuationRing_atMaximal.mpr
    ⟨inferInstance, ?_⟩
  intro q hq neq
  let T := Localization.AtPrime q
  apply ((IsDiscreteValuationRing.TFAE T (IsLocalization.AtPrime.not_isField S neq T)).out 5 1).mp
  obtain ⟨t, ht, divides⟩ := gen q hq
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q T]
  refine ⟨algebraMap S T t, le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_)
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ ht))⟩
  intro z hz
  obtain ⟨s, hs, y, eq⟩ := divides z hz
  have unit : IsUnit (algebraMap S T s) := IsLocalization.map_units T (⟨s, hs⟩ : q.primeCompl)
  exact Ideal.mem_span_singleton.mpr
    (unit.dvd_mul_left.mp ⟨algebraMap S T y, by rw [← map_mul, eq, map_mul]⟩)

end Normalization

section Points

variable {D S : Type*} [CommRing D] [IsDomain D] [IsLocalRing D]
    [CommRing S] [IsDedekindDomain S] [Algebra D S] [Module.Finite D S]

omit [IsDomain D] [IsDedekindDomain S] in
private theorem lies (q : MaximalSpectrum S) : q.asIdeal.LiesOver (maximalIdeal D) := by
  let : Algebra.IsIntegral D S := Algebra.IsIntegral.of_finite D S
  exact ⟨(IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal
    q.asIdeal)).symm⟩

private theorem finitePoints (hn : maximalIdeal D ≠ ⊥)
    [Module.IsTorsionFree D S] : Finite (MaximalSpectrum S) := by
  classical
  let f : MaximalSpectrum S → ↥(primesOverFinset (maximalIdeal D) S) := fun q =>
    ⟨q.asIdeal, (mem_primesOverFinset_iff hn S).mpr ⟨inferInstance, lies q⟩⟩
  exact Finite.of_injective f fun _ _ e => MaximalSpectrum.ext (congrArg Subtype.val e)

omit [IsDedekindDomain S] in
private theorem pointLocal (D : Type*) [CommRing D] [IsDomain D] [IsLocalRing D]
    [Algebra D S] [Module.Finite D S] (q : MaximalSpectrum S) :
    IsLocalHom (algebraMap D (Localization.AtPrime q.asIdeal)) := by
  let : q.asIdeal.LiesOver (maximalIdeal D) := lies q
  constructor
  intro x unit
  apply notMem_maximalIdeal.mp
  intro hx
  apply notMem_maximalIdeal.mpr unit
  rw [IsScalarTower.algebraMap_apply D S (Localization.AtPrime q.asIdeal),
    IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q.asIdeal) q.asIdeal]
  exact (q.asIdeal.mem_of_liesOver (maximalIdeal D) x).mp hx

end Points

section Weights

variable {C D S : Type*} [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
    [CommRing D] [IsDomain D] [IsLocalRing D] [Algebra C D]
    [CommRing S] [IsDedekindDomain S] [Algebra D S] [Module.Finite D S]
    [Algebra C S] [IsScalarTower C D S]

omit [IsDomain D] in
private theorem orderWeight [Module.IsTorsionFree C S] [Module.IsTorsionFree D S]
    (q : MaximalSpectrum S) [IsLocalHom (algebraMap D (Localization.AtPrime q.asIdeal))]
    (hcenter : (maximalIdeal D).LiesOver (maximalIdeal C))
    (degree : (maximalIdeal D).inertiaDeg C = 1) (π : C) (hπ : Irreducible π) :
    (Module.finrank (ResidueField D) (ResidueField (Localization.AtPrime q.asIdeal)) : ℕ∞) *
        Ring.ord (Localization.AtPrime q.asIdeal)
          (algebraMap D (Localization.AtPrime q.asIdeal) (algebraMap C D π)) =
      (q.asIdeal.ramificationIdx C * q.asIdeal.inertiaDeg C : ℕ) := by
  let T := Localization.AtPrime q.asIdeal
  let : q.asIdeal.LiesOver (maximalIdeal D) := lies q
  let : q.asIdeal.LiesOver (maximalIdeal C) :=
    Ideal.LiesOver.trans q.asIdeal (maximalIdeal D) (maximalIdeal C)
  have nonzero : q.asIdeal ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot
    (IsDiscreteValuationRing.not_a_field C) q.asIdeal
  let : IsDiscreteValuationRing T :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S nonzero T
  let : (maximalIdeal T).LiesOver q.asIdeal :=
    ⟨(IsLocalization.AtPrime.under_maximalIdeal T q.asIdeal).symm⟩
  have residue : q.asIdeal.inertiaDeg C = Module.finrank (ResidueField D) (ResidueField T) := by
    have atPoint : (maximalIdeal T).inertiaDeg D = q.asIdeal.inertiaDeg D := by
      rw [Ideal.inertiaDeg_tower (R := D) q.asIdeal (maximalIdeal T),
        IsLocalization.AtPrime.inertiaDeg_maximalIdeal_eq_one q.asIdeal T, mul_one]
    rw [Ideal.inertiaDeg_tower (R := C) (maximalIdeal D) q.asIdeal, degree, one_mul, ← atPoint]
    let : (maximalIdeal T).LiesOver (maximalIdeal D) :=
      ⟨(IsLocalRing.maximalIdeal_comap (algebraMap D T)).symm⟩
    rw [Ideal.inertiaDeg_eq_of_isMaximal (maximalIdeal D) (maximalIdeal T)]
    rfl
  let x := algebraMap C S π
  have nz : algebraMap S T x ≠ 0 := by
    apply (map_ne_zero_iff _ (IsLocalization.injective (M := q.asIdeal.primeCompl) T
      q.asIdeal.primeCompl_le_nonZeroDivisors)).mpr
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective C S)).mpr hπ.ne_zero
  have order : (q.asIdeal.ramificationIdx C : ℕ∞) = Ring.ord T (algebraMap S T x) := by
    have nat : q.asIdeal.ramificationIdx C = (Ring.ord T (algebraMap S T x)).toNat := by
      rw [Ideal.ramificationIdx_def, ← q.asIdeal.over_def (maximalIdeal C), hπ.maximalIdeal_eq,
        Ideal.map_span, Set.image_singleton]
      rfl
    rw [nat, ENat.natCast_toNat (Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero nz))]
  have coord : algebraMap D T (algebraMap C D π) = algebraMap S T x := by
    rw [IsScalarTower.algebraMap_apply D S T, ← IsScalarTower.algebraMap_apply C D S]
  rw [Nat.cast_mul, order, residue, coord, mul_comm]

end Weights

private abbrev Branch (C D L : Type*) [CommRing C] [IsLocalRing C] [CommRing D] [Field L]
    [Algebra C L] [Algebra D L] :=
  {V : ValuationSubring L // (∀ c : C, algebraMap C L c ∈ V) ∧
    (∀ x : D, algebraMap D L x ∈ V) ∧
    ∀ c : C, algebraMap C L c ∈ V.nonunits ↔ c ∈ maximalIdeal C}

private noncomputable def weight {C D L : Type*} [CommRing C] [IsLocalRing C]
    [CommRing D] [Field L] [Algebra C L] [Algebra D L] (V : Branch C D L) : ℕ∞ :=
  let : Algebra C ↥V.val := ((algebraMap C L).codRestrict V.val V.property.1).toAlgebra
  ((maximalIdeal ↥V.val).ramificationIdx C *
    (maximalIdeal ↥V.val).inertiaDeg C : ℕ)

section Branches

variable {C D S L : Type*} [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
  [CommRing D] [IsDomain D] [IsLocalRing D] [Algebra C D]
  [CommRing S] [IsDedekindDomain S] [Algebra D S] [Module.Finite D S]
  [Algebra C S] [IsScalarTower C D S] [Field L] [Algebra D L] [Algebra C L]
  [Algebra S L] [IsFractionRing S L] [IsScalarTower C S L] [IsScalarTower D S L]

omit [IsDomain D] [IsLocalRing D] in
private theorem contain (S : Type*) [CommRing S] [Algebra D S] [Module.Finite D S]
    [Algebra S L] [IsScalarTower D S L] (V : ValuationSubring L)
    (hv : ∀ d : D, algebraMap D L d ∈ V) (s : S) : algebraMap S L s ∈ V := by
  let : Algebra D ↥V := ((algebraMap D L).codRestrict V hv).toAlgebra
  let : IsScalarTower D ↥V L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra.IsIntegral D S := Algebra.IsIntegral.of_finite D S
  have integ : IsIntegral D (algebraMap S L s) :=
    (Algebra.IsIntegral.isIntegral (R := D) s).map (IsScalarTower.toAlgHom D S L)
  obtain ⟨y, ey⟩ := IsIntegrallyClosed.isIntegral_iff.mp (integ.tower_top (A := V))
  change (y : L) = algebraMap S L s at ey
  rw [← ey]
  exact y.property

private theorem branchSum (K : Type*) [Field K] [Algebra C K] [IsFractionRing C K]
    [Algebra K L] [IsScalarTower C K L]
    [Module.IsTorsionFree D S] [Fintype (MaximalSpectrum S)]
    (hn : maximalIdeal D ≠ ⊥) (hc : (maximalIdeal D).LiesOver (maximalIdeal C)) :
    {V : ValuationSubring L | ∀ d : D, algebraMap D L d ∈ V}.Finite ∧
    (∑ q : MaximalSpectrum S,
      ((q.asIdeal.ramificationIdx C * q.asIdeal.inertiaDeg C : ℕ) : ℕ∞)) =
      ∑ᶠ V : Branch C D L, weight V := by
  classical
  let v (q : MaximalSpectrum S) : HeightOneSpectrum S :=
    let : q.asIdeal.LiesOver (maximalIdeal D) := lies q
    ⟨q.asIdeal, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot hn q.asIdeal⟩
  let W (q : MaximalSpectrum S) := (v q).valuationSubringAtPrime L
  have loc (q : MaximalSpectrum S) : IsLocalization q.asIdeal.primeCompl (W q) :=
    Localization.subalgebra.isLocalization_ofField L q.asIdeal.primeCompl
      q.asIdeal.primeCompl_le_nonZeroDivisors
  have center (q : MaximalSpectrum S) (s : S) :
      algebraMap S L s ∈ (W q).nonunits ↔ s ∈ q.asIdeal := by
    let : IsLocalization q.asIdeal.primeCompl (W q) := loc q
    change ((algebraMap S (W q) s : W q) : L) ∈ (W q).nonunits ↔ _
    rw [ValuationSubring.coe_mem_nonunits_iff,
      IsLocalization.AtPrime.to_map_mem_maximal_iff (W q) q.asIdeal]
  have lift (V : ValuationSubring L) (hV : ∀ d : D, algebraMap D L d ∈ V) (h : V ≠ ⊤) :
      ∃ q : MaximalSpectrum S, W q = V := by
    obtain ⟨p, ep, _⟩ := V.exists_eq_valuationSubringAtPrime_of_forall_algebraMap_mem
      (contain S V hV) h
    let q : MaximalSpectrum S := ⟨p.asIdeal, p.isPrime.isMaximal p.ne_bot⟩
    refine ⟨q, ?_⟩
    change (v q).valuationSubringAtPrime L = V
    rw [show v q = p from HeightOneSpectrum.ext rfl, ← ep]
  constructor
  · refine Set.Finite.of_sdiff ?_ (Set.finite_singleton (⊤ : ValuationSubring L))
    exact (Set.finite_range W).subset fun V hV => lift V hV.1 hV.2
  let point (q : MaximalSpectrum S) : Branch C D L :=
    ⟨W q, fun c => by
      rw [IsScalarTower.algebraMap_apply C S L]
      exact (algebraMap S (W q) _).property,
     fun d => by
      rw [IsScalarTower.algebraMap_apply D S L]
      exact (algebraMap S (W q) _).property,
     fun c => by
      let : q.asIdeal.LiesOver (maximalIdeal D) := lies q
      let : q.asIdeal.LiesOver (maximalIdeal C) := Ideal.LiesOver.trans _ (maximalIdeal D) _
      rw [IsScalarTower.algebraMap_apply C S L, center]
      exact (q.asIdeal.mem_of_liesOver _ c).symm⟩
  have bij : Function.Bijective point := by
    constructor
    · intro p q e
      have eq : W p = W q := congrArg Subtype.val e
      apply MaximalSpectrum.ext
      ext s
      rw [← center p, ← center q, eq]
    · intro V
      obtain ⟨q, eq⟩ := lift V.val V.property.2.1
        (ValuationSubring.DVR.ne_top_of_over K V.val ⟨V.property.1, V.property.2.2⟩)
      exact ⟨q, Subtype.ext eq⟩
  rw [← finsum_eq_sum_of_fintype]
  refine finsum_eq_of_bijective point bij fun q => ?_
  let : IsLocalization q.asIdeal.primeCompl (W q) := loc q
  let : IsDiscreteValuationRing (W q) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S (v q).ne_bot (W q)
  let : Algebra C (W q) := ((algebraMap C L).codRestrict (W q) (point q).property.1).toAlgebra
  let : IsScalarTower C S (W q) := IsScalarTower.of_algebraMap_eq fun c =>
    Subtype.ext (IsScalarTower.algebraMap_apply C S L c)
  exact congrArg (Nat.cast : ℕ → ℕ∞)
    (IsLocalization.AtPrime.ramificationIdx_mul_inertiaDeg_maximalIdeal C q.asIdeal
      (IsDiscreteValuationRing.not_a_field (W q))).symm

end Branches

end LocalCurveBranches

open LocalCurveBranches

theorem IsLocalRing.length_quotient_map_maximalIdeal_eq_finsum_ramificationIdx_mul_inertiaDeg
    {C : Type*} [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
    (K : Type*) [Field K] [Algebra C K] [IsFractionRing C K]
    {D : Type*} [CommRing D] [IsDomain D] [IsLocalRing D] [IsNoetherianRing D] [Algebra C D]
    (hDmax : ∀ c : C, algebraMap C D c ∈ maximalIdeal D ↔ c ∈ maximalIdeal C)
    (hDres : ∀ d : D, ∃ c : C, d - algebraMap C D c ∈ maximalIdeal D)
    (hDdim : Ring.DimensionLEOne D) (hDnf : maximalIdeal D ≠ ⊥)
    (κ : Type*) [Field κ] [Algebra D κ] [IsFractionRing D κ] [Algebra C κ] [IsScalarTower C D κ]
    [Algebra K κ] [IsScalarTower C K κ] [FiniteDimensional K κ] [Algebra.IsSeparable K κ] :
    {B : ValuationSubring κ | ∀ d : D, algebraMap D κ d ∈ B}.Finite ∧
    Module.length D (D ⧸ (maximalIdeal C).map (algebraMap C D)) =
      ∑ᶠ B : {B : ValuationSubring κ // (∀ c : C, algebraMap C κ c ∈ B) ∧ (∀ d : D, algebraMap D κ
        d ∈ B) ∧
          ∀ c : C, algebraMap C κ c ∈ B.nonunits ↔ c ∈ maximalIdeal C},
        ((let : Algebra C ↥B.val := ((algebraMap C κ).codRestrict B.val B.property.1).toAlgebra
          (maximalIdeal ↥B.val).ramificationIdx C *
            (maximalIdeal ↥B.val).inertiaDeg C
            : ℕ) : ℕ∞) := by
  classical
  let : Ring.DimensionLEOne D := hDdim
  let : Ring.KrullDimLE 1 D :=
    Ring.KrullDimLE.mk₁' fun _ hp hprime => Ring.DimensionLEOne.maximalOfPrime hp hprime
  let : IsLocalHom (algebraMap C D) := ⟨fun c hu => notMem_maximalIdeal.mp
    (fun hc => notMem_maximalIdeal.mpr hu ((hDmax c).mpr hc))⟩
  have center : (maximalIdeal D).LiesOver (maximalIdeal C) :=
    ⟨(IsLocalRing.maximalIdeal_comap (algebraMap C D)).symm⟩
  have degree : (maximalIdeal D).inertiaDeg C = 1 := by
    rw [Ideal.inertiaDeg_eq_of_isMaximal (maximalIdeal C) (maximalIdeal D)]
    change Module.finrank (ResidueField C) (ResidueField D) = 1
    apply Module.finrank_of_bijective_algebraMap
    refine ⟨(algebraMap (ResidueField C) (ResidueField D)).injective, ?_⟩
    intro y
    obtain ⟨d, rfl⟩ := IsLocalRing.residue_surjective (R := D) y
    obtain ⟨c, hc⟩ := hDres d
    refine ⟨residue C c, ?_⟩
    rw [ResidueField.algebraMap_residue]
    exact ((Ideal.Quotient.eq (I := maximalIdeal D)).mpr hc).symm
  obtain ⟨S, fin, _, gen⟩ :=
    IsDiscreteValuationRing.exists_finite_locallyPrincipalOverring (C := C) K (κ := κ) (A := D)
  let : IsDedekindDomain S := normalModel S gen
  let : FaithfulSMul S κ := (faithfulSMul_iff_algebraMap_injective S κ).mpr Subtype.val_injective
  let : IsFractionRing S κ := IsFractionRing.of_field S κ fun z => by
    obtain ⟨a, b, _, hz⟩ := IsFractionRing.div_surjective (A := D) z
    exact ⟨algebraMap D S a, algebraMap D S b, hz.symm⟩
  have j : Function.Injective (algebraMap D S) := fun _ _ e =>
    IsFractionRing.injective D κ (congrArg Subtype.val e)
  let : Module.IsTorsionFree D S := Module.isTorsionFree_iff_algebraMap_injective.mpr j
  let : Module.IsTorsionFree C S := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (algebraMap_injective_of_field_isFractionRing (R := C) (S := S) K κ)
  let : Finite (MaximalSpectrum S) := finitePoints hDnf
  let : Fintype (MaximalSpectrum S) := Fintype.ofFinite _
  let : ∀ q : MaximalSpectrum S, IsLocalHom (algebraMap D (Localization.AtPrime q.asIdeal)) :=
    pointLocal D
  obtain ⟨finite, total⟩ := branchSum (S := S) (L := κ) K hDnf center
  refine ⟨finite, ?_⟩
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible C
  have nz : algebraMap C D π ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap_injective_of_field_isFractionRing
      (R := C) (S := D) K κ)).mpr hπ.ne_zero
  have mem : algebraMap C D π ∈ maximalIdeal D :=
    (hDmax π).mpr (hπ.maximalIdeal_eq.symm ▸ Ideal.mem_span_singleton_self π)
  have formula := Stacks.Length.ord_eq_sum_finrank_mul_ord j (conductor κ)
    (maximalNotAssociated j _ mem nz) (mem_nonZeroDivisors_of_ne_zero nz)
  refine Eq.trans ?_ total
  have mapped : (maximalIdeal C).map (algebraMap C D) = Ideal.span {algebraMap C D π} := by
    rw [hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  rw [mapped]
  refine formula.trans ?_
  exact Finset.sum_congr rfl fun q _ => orderWeight q center degree π hπ
