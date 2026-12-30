/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationInertiaDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationWildDecompositionNormal
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationWildGroup
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationWildProP
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationWildTopology
public import Nyll.EtaleFundamentalGroups.Inertia.ActualTameQuotientGroup
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal
public import Nyll.ProCGroups.ProC.Subgroups.Closed
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv
public import Nyll.ProCGroups.Topologies.QuotientMaps
public import Nyll.ValuedFieldTheory.LocalField.DiscreteValuationField.PadicField
public import Nyll.ValuedFieldTheory.Valuation.Henselian.AlgebraicIntegralClosure
public import Mathlib.Algebra.Ring.Action.Group
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Ideal.Pointwise
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# The actual p-adic tame quotient

The integral closure of the p-adic valuation ring is local, so its decomposition group
is the whole separable absolute Galois group. The original wild subgroup gives a
closed normal subgroup of this group and the canonical continuous tame projection.
-/

@[expose] public section

noncomputable section

namespace JannsenWingberg.ArithmeticTame

open CategoryTheory SchemeTheory
open EtaleFundamentalGroups.Inertia
open scoped Pointwise

variable (p : ℕ) [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure ℚ_[p]
local notation "Ap" => ℤ_[p]
local notation "Bp" => CommAlgCat.carrier (normalizationCommAlgCat Ap Ωp)
local notation "Gp" => Gal(Ωp/Kp)

open LocalFieldTheory.DiscreteValuationField.Examples.Qp

/-- The integral closure of the p-adic integer ring in the separable closure is local. -/
theorem padicNormalization_isLocalRing : IsLocalRing Bp := by
  let F := padicCompleteDVF p
  let V := F.valuation.valuationSubring
  let : HenselianRing V (IsLocalRing.maximalIdeal V) := F.henselianRing
  let : Algebra V Ωp := ((algebraMap Kp Ωp).comp (algebraMap V Kp)).toAlgebra
  let : IsScalarTower V Kp Ωp := IsScalarTower.of_algebraMap_eq' rfl
  let e : Ap ≃+* V := padicIntEquivValuationSubring p
  have he : (algebraMap V Ωp).comp e.toRingHom = algebraMap Ap Ωp := by
    ext z
    rfl
  let W : ValuationSubring Ωp :=
    { (integralClosure Ap Ωp).toSubring with
      mem_or_inv_mem' := by
        intro z
        change IsIntegral Ap z ∨ IsIntegral Ap z⁻¹
        rcases ValuationTheory.Henselian.integralClosure_mem_or_inv_of_henselianRing V z
          with hz | hz
        · exact Or.inl ((e.isIntegral_iff he z).mpr hz)
        · exact Or.inr ((e.isIntegral_iff he z⁻¹).mpr hz) }
  exact inferInstanceAs (IsLocalRing W)

/-- The Henselian p-adic normalization has full decomposition group in the separable closure. -/
def padicDecompositionEquiv (Qp : Ideal Bp) [Qp.IsMaximal] :
    (normalizationDecompositionGroup Ap Kp Ωp Qp).carrier ≃* Gp := by
  let : IsLocalRing Bp := padicNormalization_isLocalRing p
  let : MulSemiringAction Gp Bp := normalizationCommAlgGaloisAction Ap Kp Ωp
  refine MulEquiv.ofBijective (normalizationDecompositionInclusion Ap Kp Ωp Qp)
    ⟨Subtype.val_injective, ?_⟩
  intro g
  refine ⟨⟨g, ?_⟩, rfl⟩
  change g • Qp = Qp
  rw [IsLocalRing.eq_maximalIdeal (inferInstance : Qp.IsMaximal), Ideal.pointwise_smul_def]
  exact IsLocalRing.map_ringEquiv_maximalIdeal (MulSemiringAction.toRingEquiv Gp Bp g)

/-- The original wild subgroup inside the actual absolute Galois group of `ℚ_p`. -/
def padicWildSubgroup (Qp : Ideal Bp) [Qp.IsMaximal] : Subgroup Gp :=
  ((actualNormalizationWildSubgroup Ap Kp Ωp Qp).map
    (actualNormalizationInertiaToDecomposition Ap Kp Ωp Qp)).map
      (normalizationDecompositionInclusion Ap Kp Ωp Qp)

instance padicWildSubgroup_normal (Qp : Ideal Bp) [Qp.IsMaximal] :
    (padicWildSubgroup p Qp).Normal :=
  (actualNormalizationWildSubgroup_normal_in_decomposition Ap Kp Ωp Qp).map
    (normalizationDecompositionInclusion Ap Kp Ωp Qp)
    (padicDecompositionEquiv p Qp).surjective

variable (Qp : Ideal (normalizationCommAlgCat ℤ_[p] (SeparableClosure ℚ_[p])).carrier)
  [Qp.IsMaximal]

local notation "Ip" => GrpCat.carrier (actualNormalizationInertiaGroup Ap Kp Ωp Qp)
local notation "Pp" => actualNormalizationWildSubgroup Ap Kp Ωp Qp
local notation "iMap" => actualNormalizationInertiaToDecomposition Ap Kp Ωp Qp
local notation "dMap" => normalizationDecompositionInclusion Ap Kp Ωp Qp

/-- The original inertia inclusion is continuous for the induced Krull topology. -/
def padicInertiaInclusion : Ip →ₜ* Gp where
  toMonoidHom := (dMap).comp iMap
  continuous_toFun := by
    change Continuous (actualNormalizationInertiaElement Ap Kp Ωp Qp)
    exact continuous_induced_dom

/-- The original wild inertia image is a closed subgroup of the absolute Galois group. -/
theorem padicWildSubgroup_isClosed :
    IsClosed (padicWildSubgroup p Qp : Set Gp) := by
  let f := padicInertiaInclusion p Qp
  have : T2Space Gp := krullTopology_t2
  have hI : CompactSpace Ip := actualNormalizationInertia_compactSpace Ap Kp Ωp Qp
  have hp : IsCompact (Pp : Set Ip) :=
    (actualNormalizationWildSubgroup_isClosed Ap Kp Ωp Qp).isCompact
  rw [padicWildSubgroup, Subgroup.map_map, Subgroup.coe_map]
  exact (hp.image f.continuous_toFun).isClosed

/-- The quotient of the actual absolute Galois group by its original wild subgroup. -/
abbrev PadicTameQuotient :=
  Gp ⧸ padicWildSubgroup p Qp

instance padicTameQuotient_t2Space :
    T2Space (PadicTameQuotient p Qp) := by
  have : IsClosed (padicWildSubgroup p Qp : Set Gp) := padicWildSubgroup_isClosed p Qp
  infer_instance

instance padicTameQuotient_totallyDisconnectedSpace :
    TotallyDisconnectedSpace (PadicTameQuotient p Qp) := by
  have : T2Space Gp := krullTopology_t2
  exact ProCGroups.totallyDisconnectedSpace_quotient_closedNormal _
    (padicWildSubgroup_isClosed p Qp)

/-- The literal projection from the p-adic absolute Galois group onto its tame quotient. -/
def padicTameProjection : Gp →ₜ* PadicTameQuotient p Qp where
  toMonoidHom := QuotientGroup.mk' (padicWildSubgroup p Qp)
  continuous_toFun := QuotientGroup.continuous_mk

/-- The literal projection to the tame quotient is onto. -/
theorem padicTameProjection_surjective :
    Function.Surjective (padicTameProjection p Qp) :=
  QuotientGroup.mk'_surjective (padicWildSubgroup p Qp)

/-- The inclusion reflects membership in the original wild subgroup. -/
theorem padicInertiaInclusion_mem_wild_iff (x : Ip) :
    padicInertiaInclusion p Qp x ∈ padicWildSubgroup p Qp ↔ x ∈ Pp := by
  rw [padicWildSubgroup, Subgroup.map_map]
  change ((dMap).comp iMap) x ∈ (Pp).map ((dMap).comp iMap) ↔ x ∈ Pp
  constructor
  · rintro ⟨y, hy, h⟩
    have : y = x := Subtype.val_injective h
    exact this ▸ hy
  · intro h
    exact ⟨x, h, rfl⟩

/-- Original wild inertia in the actual p-adic absolute Galois group is pro-`p`. -/
theorem padicWildSubgroup_hasPGroupOpenNormalBasis :
    ProCGroups.ProC.HasPGroupOpenNormalBasis p (padicWildSubgroup p Qp) := by
  let f := padicInertiaInclusion p Qp
  have hf (x : Pp) : f x.val ∈ padicWildSubgroup p Qp :=
    (padicInertiaInclusion_mem_wild_iff p Qp x.val).2 x.property
  let fP : Pp →ₜ* padicWildSubgroup p Qp :=
    { toMonoidHom := (f.toMonoidHom.comp (Pp).subtype).codRestrict _ hf
      continuous_toFun :=
        (f.continuous_toFun.comp continuous_subtypeVal).subtype_mk hf }
  have hfP : Function.Surjective fP := by
    intro x
    have hx := x.property
    change x.val ∈ (((Pp).map iMap).map dMap) at hx
    rw [Subgroup.map_map] at hx
    obtain ⟨y, hy, h⟩ := Subgroup.mem_map.mp hx
    exact ⟨⟨y, hy⟩, Subtype.ext h⟩
  have hfP_injective : Function.Injective fP := by
    intro x y h
    apply Subtype.ext
    exact Subtype.ext (congrArg (fun t : padicWildSubgroup p Qp => t.val) h)
  have : CompactSpace Pp := actualNormalizationWildGroup_compactSpace Ap Kp Ωp Qp
  have : T2Space Gp := krullTopology_t2
  let e := ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2 fP.toMonoidHom
    fP.continuous_toFun ⟨hfP_injective, hfP⟩
  let r := PadicInt.residueField (p := p)
  have : CharP (IsLocalRing.ResidueField Ap) p := r.toRingHom.charP r.injective p
  exact ProCGroups.ProC.HasOpenNormalBasisInClass.ofContinuousMulEquiv (G := Pp)
    (actualNormalizationWildGroup_hasPGroupOpenNormalBasis Ap Kp Ωp Qp p) e

/-- The original inertia image in `G/P`, with domain the actual inertia quotient. -/
def padicTameInertia :
    (actualTameQuotientGroup Ap Kp Ωp Qp).carrier →ₜ* PadicTameQuotient p Qp := by
  have : (Pp).Normal := actualNormalizationWildSubgroup_normal Ap Kp Ωp Qp
  change (Ip ⧸ Pp) →ₜ* PadicTameQuotient p Qp
  let f := (padicTameProjection p Qp).comp (padicInertiaInclusion p Qp)
  exact ProCGroups.QuotientGroup.liftₜ Pp f (fun x hx =>
    (QuotientGroup.eq_one_iff (padicInertiaInclusion p Qp x)).2
      ((padicInertiaInclusion_mem_wild_iff p Qp x).2 hx))

/-- The inclusion of tame inertia retains the original Galois representative. -/
theorem padicTameInertia_projection (x : Ip) :
    padicTameInertia p Qp ((actualTameQuotientProjection Ap Kp Ωp Qp).hom' x) =
      padicTameProjection p Qp (padicInertiaInclusion p Qp x) := by
  rfl

/-- The original inertia quotient embeds into the actual tame Galois quotient. -/
theorem padicTameInertia_injective :
    Function.Injective (padicTameInertia p Qp) := by
  apply (injective_iff_map_eq_one (padicTameInertia p Qp)).mpr
  intro x hx
  obtain ⟨y, rfl⟩ := actualTameQuotientProjection_surjective Ap Kp Ωp Qp x
  change padicTameInertia p Qp ((actualTameQuotientProjection Ap Kp Ωp Qp).hom' y) = 1 at hx
  rw [padicTameInertia_projection] at hx
  have hy := (QuotientGroup.eq_one_iff (padicInertiaInclusion p Qp y)).mp hx
  apply MonoidHom.mem_ker.mp
  rw [actualTameQuotientProjection_ker]
  exact (padicInertiaInclusion_mem_wild_iff p Qp y).1 hy

end JannsenWingberg.ArithmeticTame
