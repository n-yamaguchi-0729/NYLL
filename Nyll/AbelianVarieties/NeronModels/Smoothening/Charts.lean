/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.RingTheory.Smooth.Kaehler
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Choose
public import Nyll.SchemeTheory.LocalGeometry.DVRStalks
public import Nyll.SchemeTheory.LocalGeometry.SmoothnessDefect
public import Nyll.AbelianVarieties.NeronModels.StalkExtensions
public import Nyll.AbelianVarieties.NeronModels.WeakModel
public import Nyll.SchemeTheory.RingTheory.Smooth.DifferentialCriteria
public import StacksFrontier.RingTheory.Rig.RigEtaleLocus

/-! # Smoothening bounds and affine smooth/free loci -/

@[expose] public section

section

namespace NeronModelInfra.SmootheningBounds

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

universe v w

open TensorProduct IsLocalRing

noncomputable section

namespace NeronSmootheningBound

/-- A splitting on the principal open descends, up to a power of the
denominator. Localize Hom twice, first for the lift and then for its equation. -/
private theorem clearSection {A M F : Type u} [CommRing A]
    [AddCommGroup M] [Module A M] [Module.FinitePresentation A M]
    [AddCommGroup F] [Module A F] (q : F →ₗ[A] M) (hq : Function.Surjective q)
    (p : A) (B : Type u) [CommRing B] [Algebra A B] [IsLocalization.Away p B]
    [Module.Projective B (B ⊗[A] M)] :
    ∃ (d : ℕ) (s : M →ₗ[A] F), q.comp s = p ^ d • LinearMap.id := by
  let T := Submonoid.powers p
  let i := TensorProduct.mk A B M 1
  let j := TensorProduct.mk A B F 1
  let lifts := IsLocalizedModule.mapExtendScalars T i j B
  let ends := IsLocalizedModule.mapExtendScalars T i i B
  obtain ⟨σ, split⟩ := Module.projective_lifting_property (q.baseChange B)
    LinearMap.id (LinearMap.baseChange_surjective B hq)
  obtain ⟨⟨s, ⟨_, c, rfl⟩⟩, hs⟩ := IsLocalizedModule.surj T lifts σ
  change p ^ c • σ = lifts s at hs
  have same : ends (q.comp s) = ends (p ^ c • LinearMap.id) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro b m
    have gen : b ⊗ₜ[A] m = b • i m := by
      rw [show i m = (1 : B) ⊗ₜ[A] m from rfl, smul_tmul', smul_eq_mul, mul_one]
    rw [gen, map_smul, map_smul]
    apply congrArg (b • ·)
    have ev (f : M →ₗ[A] M) : ends f (i m) = i (f m) :=
      IsLocalizedModule.map_apply T i i f m
    have lift : lifts s (i m) = j (s m) := IsLocalizedModule.map_apply T i j s m
    rw [← hs, LinearMap.smul_apply] at lift
    have base : q.baseChange B (j (s m)) = i (q (s m)) :=
      by simp only [j, i, TensorProduct.mk_apply, LinearMap.baseChange_tmul]
    have sec : q.baseChange B (σ (i m)) = i m := LinearMap.congr_fun split _
    rw [ev, ev, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      ← base, ← lift, ← algebraMap_smul B (p ^ c) (σ (i m)), map_smul, sec,
      algebraMap_smul, map_smul]
  obtain ⟨⟨_, k, rfl⟩, he⟩ := IsLocalizedModule.exists_of_eq (S := T) same
  change p ^ k • q.comp s = p ^ k • (p ^ c • LinearMap.id) at he
  exact ⟨k + c, p ^ k • s, by rw [LinearMap.comp_smul, he, ← mul_smul, pow_add]⟩

/-- Torsion killed by a uniformizer power embeds into the corresponding
reduction. Tensoring a generating family bounds the length of that reduction. -/
private theorem boundReduction {S M : Type u} [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] [AddCommGroup M] [Module S M] {n : ℕ}
    (q : (Fin n → S) →ₗ[S] M) (hq : Function.Surjective q)
    {p : S} (hp : Irreducible p) (d : ℕ)
    (kill : ∀ m ∈ Submodule.torsion S M, p ^ d • m = 0) :
    Module.length S (Submodule.torsion S M) ≤ (n * d : ℕ) := by
  classical
  let I := Ideal.span {p ^ d}
  let Q := I • (⊤ : Submodule S M)
  have mono : Function.Injective (Q.mkQ.comp (Submodule.torsion S M).subtype) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro t ht
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at ht
    change t.val ∈ (Ideal.span {p ^ d} • (⊤ : Submodule S M)) at ht
    rw [Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists] at ht
    obtain ⟨m, _, hm⟩ := ht
    refine (Submodule.mem_bot S).mpr (Subtype.ext (hm.symm.trans (kill m ?_)))
    obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff _).mp t.property
    refine (Submodule.mem_torsion_iff _).mpr
      ⟨r * ⟨p ^ d, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero d hp.ne_zero)⟩, ?_⟩
    change ((r : S) * p ^ d) • m = 0
    rw [mul_smul, hm]
    exact hr
  refine (Module.length_le_of_injective _ mono).trans ?_
  unfold Q
  rw [← (TensorProduct.quotTensorEquivQuotSMul M I).length_eq]
  refine (Module.length_le_of_surjective _ (LinearMap.lTensor_surjective (S ⧸ I) hq)).trans ?_
  have size : Module.length S (S ⧸ I) = d := by
    unfold I
    rw [← Ideal.span_singleton_pow, ← hp.maximalIdeal_eq]
    exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal S d
  rw [((TensorProduct.piScalarRight S (S ⧸ I) (S ⧸ I) (Fin n)).restrictScalars S).length_eq,
    Module.length_pi_of_fintype, size]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
    le_refl]

private theorem boundSpecializations {A M : Type u} [CommRing A]
    [AddCommGroup M] [Module A M] [Module.FinitePresentation A M]
    (p : A) (B : Type u) [CommRing B] [Algebra A B] [IsLocalization.Away p B]
    [Module.Projective B (B ⊗[A] M)] :
    ∃ C : ℕ, ∀ (S : Type u) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Algebra A S],
      Irreducible (algebraMap A S p) →
      Module.length S (Submodule.torsion S (S ⊗[A] M)) ≤ C := by
  classical
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := A) (M := M)
  let q := Fintype.linearCombination A v
  have hq : Function.Surjective q :=
    LinearMap.range_eq_top.mp (by unfold q; rw [Fintype.range_linearCombination, hv])
  obtain ⟨d, s, hs⟩ := clearSection q hq p B
  refine ⟨n * d, fun S _ _ _ _ hp => ?_⟩
  let e := TensorProduct.piScalarRight A S S (Fin n)
  refine boundReduction ((q.baseChange S).comp e.symm.toLinearMap)
    ((LinearMap.baseChange_surjective S hq).comp e.symm.surjective) hp d ?_
  intro m hm
  obtain ⟨⟨r, hr⟩, h⟩ := (Submodule.mem_torsion_iff _).mp hm
  have zero : s.baseChange S m = 0 := by
    apply e.injective
    apply smul_right_injective _ (nonZeroDivisors.ne_zero hr)
    change r • m = 0 at h
    dsimp only
    rw [← map_smul, ← map_smul, h, map_zero, map_zero, smul_zero]
  have eq := congrArg (fun f : M →ₗ[A] M => f.baseChange S) hs
  simp only [LinearMap.baseChange_comp, LinearMap.baseChange_smul, LinearMap.baseChange_id] at eq
  have eqm := LinearMap.congr_fun eq m
  rw [LinearMap.comp_apply, zero, map_zero, LinearMap.smul_apply, LinearMap.id_apply] at eqm
  rw [← map_pow, algebraMap_smul]
  exact eqm.symm

theorem length_torsion_eq_of_equiv {S : Type u} [CommRing S] {M : Type v} {M' : Type w}
    [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M'] (e : M ≃ₗ[S] M') :
    Module.length S (Submodule.torsion S M) = Module.length S (Submodule.torsion S M') := by
  have transport : (Submodule.torsion S M).map e.toLinearMap = Submodule.torsion S M' := by
    ext y
    rw [Submodule.mem_map_equiv, Submodule.mem_torsion_iff, Submodule.mem_torsion_iff]
    apply exists_congr
    intro r
    change (r : S) • e.symm y = 0 ↔ (r : S) • y = 0
    rw [← map_smul, map_eq_zero_iff _ e.symm.injective]
  rw [← transport]
  exact (e.submoduleMap _).length_eq

/-- The length at a point can be computed before or after a formally étale change of chart. -/
theorem length_after_etale (R A B C : Type u) [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Algebra A C] [Algebra B C] [IsScalarTower A B C] [Algebra.FormallyEtale A B] :
    Module.length C (Submodule.torsion C (C ⊗[B] Ω[B⁄R])) =
      Module.length C (Submodule.torsion C (C ⊗[A] Ω[A⁄R])) :=
  length_torsion_eq_of_equiv
    (((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A B).symm.baseChange B C _ _).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange A B C C Ω[A⁄R]))

/-- A point over a specified ring map induces the same scalar tower through
its closed stalk. This also applies to the identity map of an affine scheme. -/
theorem pointTower {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing S] [Algebra R S]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) (a : Spec (.of S) ⟶ X)
    (ha : a ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R S))) :
    let : Algebra R (X.presheaf.stalk (a (closedPoint S))) := stalkAlgebra f _
    let : Algebra (X.presheaf.stalk (a (closedPoint S))) S := pointAlgebra a
    IsScalarTower R (X.presheaf.stalk (a (closedPoint S))) S := by
  intro base eval
  have eq : CommRingCat.ofHom (algebraMap R S) =
      CommRingCat.ofHom (stalkAlgebraMap f (a (closedPoint S))) ≫ Scheme.stalkClosedPointTo a := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← ha]
    have factor := fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra f (a (closedPoint S))
    change _ = Spec.map (CommRingCat.ofHom (stalkAlgebraMap f _)) at factor
    rw [← factor, ← Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  exact IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom eq)

theorem smoothnessDefect_comp_eq {R : Type u} [CommRing R] {U X : Scheme.{u}} (g : U ⟶ X)
    (f : X ⟶ Spec (CommRingCat.of R)) {R' : Type u} [CommRing R'] [IsLocalRing R']
    (a : Spec (CommRingCat.of R') ⟶ U) [IsIso (g.stalkMap (a (IsLocalRing.closedPoint R')))] :
    smoothnessDefect (g ≫ f) a = smoothnessDefect f (a ≫ g) := by
  let y := a (closedPoint R')
  let : Algebra R (X.presheaf.stalk (g y)) := stalkAlgebra f _
  let : Algebra R (U.presheaf.stalk y) := stalkAlgebra (g ≫ f) _
  let : Algebra (X.presheaf.stalk (g y)) R' := pointAlgebra (a ≫ g)
  let : Algebra (U.presheaf.stalk y) R' := pointAlgebra a
  let : Algebra (X.presheaf.stalk (g y)) (U.presheaf.stalk y) := (g.stalkMap y).hom.toAlgebra
  have base : CommRingCat.ofHom (stalkAlgebraMap (g ≫ f) y) =
      CommRingCat.ofHom (stalkAlgebraMap f (g y)) ≫ g.stalkMap y := by
    apply Spec.map_injective
    have src : U.fromSpecStalk y ≫ g ≫ f =
        Spec.map (CommRingCat.ofHom (stalkAlgebraMap (g ≫ f) y)) :=
      fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra (g ≫ f) y
    have dst : X.fromSpecStalk (g y) ≫ f = Spec.map (CommRingCat.ofHom (stalkAlgebraMap f (g y))) :=
      fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra f (g y)
    rw [Spec.map_comp, ← src, ← dst, ← Category.assoc (Spec.map (g.stalkMap y)),
      Scheme.SpecMap_stalkMap_fromSpecStalk, Category.assoc]
  have : IsScalarTower R (X.presheaf.stalk (g y)) (U.presheaf.stalk y) :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom base)
  have : IsScalarTower (X.presheaf.stalk (g y)) (U.presheaf.stalk y) R' :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom
      (Scheme.stalkClosedPointTo_comp (f := a) g))
  have : IsLocalization.Away (1 : X.presheaf.stalk (g y)) (U.presheaf.stalk y) :=
    IsLocalization.away_of_isUnit_of_bijective _ isUnit_one
      (ConcreteCategory.bijective_of_isIso (g.stalkMap y))
  have : Algebra.FormallyEtale (X.presheaf.stalk (g y)) (U.presheaf.stalk y) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (1 : X.presheaf.stalk (g y)))
  exact length_after_etale R (X.presheaf.stalk (g y)) (U.presheaf.stalk y) R'

open SchemeTheory.LocalGeometry.SmoothnessDefect

private theorem genericProjective {R A K : Type u} [CommRing R] [CommRing A] [Field K]
    [Algebra R A] [Algebra R K]
    (h : Smooth (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R K))))) :
    Module.Projective (A ⊗[R] K) ((A ⊗[R] K) ⊗[A] Ω[A⁄R]) := by
  let : Algebra K (A ⊗[R] K) := Algebra.TensorProduct.rightAlgebra
  have chart : Smooth (Spec.map (CommRingCat.ofHom
      ((Algebra.TensorProduct.includeRight : K →ₐ[R] A ⊗[R] K) : K →+* A ⊗[R] K))) := by
    rw [← pullbackSpecIso_inv_snd]
    infer_instance
  have sm : Algebra.Smooth K (A ⊗[R] K) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mp chart
  have : Algebra.FormallySmooth K (A ⊗[R] K) := sm.formallySmooth
  have : Algebra.IsPushout R K A (A ⊗[R] K) := Algebra.IsPushout.symm inferInstance
  have : Module.Projective (A ⊗[R] K) Ω[A ⊗[R] K⁄K] :=
    Algebra.FormallySmooth.projective_kaehlerDifferential
  exact Module.Projective.of_equiv (KaehlerDifferential.tensorKaehlerEquiv R K A _).symm

private theorem boundOpen {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [LocallyOfFiniteType f]
    (hK : Smooth (pullback.snd f (specGenericFibreInclusion R K))) {U : X.Opens}
    (hU : IsAffineOpen U) :
    ∃ n : ℕ, ∀ (S : Type u) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Algebra R S],
      Ideal.map (algebraMap R S) (maximalIdeal R) = maximalIdeal S →
      ∀ a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R S))) f,
        a.val (closedPoint S) ∈ U → smoothnessDefect f a.val ≤ n := by
  let A := Γ(X, U)
  let : Algebra R A := f.sectionsAlgebra U
  have : Algebra.FiniteType R A := finiteType_sectionsAlgebra f U hU
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  have : Module.FinitePresentation A Ω[A⁄R] := Module.finitePresentation_of_finite A _
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible R
  have := isLocalizationAway_of_irreducible K hp
  have : IsLocalization.Away (algebraMap R A p) (A ⊗[R] K) :=
    IsLocalization.Away.tensor (S := A) p K
  have : Module.Projective (A ⊗[R] K) ((A ⊗[R] K) ⊗[A] Ω[A⁄R]) := by
    apply genericProjective
    have factor : Spec.map (CommRingCat.ofHom (algebraMap R A)) = hU.fromSpec ≫ f :=
      Scheme.TwoAffineOpenCover.specMap_algebraMap_eq_fromSpec_comp f hU
    rw [factor, ← specGenericFibreInclusion_eq,
      ← pullbackRightPullbackFstIso_inv_snd_snd f (specGenericFibreInclusion R K) hU.fromSpec]
    infer_instance
  obtain ⟨n, bound⟩ := boundSpecializations (M := Ω[A⁄R]) (algebraMap R A p) (A ⊗[R] K)
  refine ⟨n, fun S _ _ _ _ h a ha => ?_⟩
  let x := a.val (closedPoint S)
  let O := X.presheaf.stalk x
  let : Algebra R O := stalkAlgebra f x
  let : Algebra A O := X.presheaf.algebra_section_stalk (⟨x, ha⟩ : U)
  let : Algebra O S := pointAlgebra a.val
  let : Algebra A S := ((algebraMap O S).comp (algebraMap A O)).toAlgebra
  have : IsScalarTower A O S := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R A O := sectionsAlgebra_isScalarTower f U x ha
  have : IsScalarTower R O S := pointTower f a.val a.property
  let P := (hU.primeIdealOf ⟨x, ha⟩).asIdeal
  have : IsLocalization.AtPrime O P := hU.isLocalization_stalk ⟨x, ha⟩
  have : Algebra.FormallyEtale A O := Algebra.FormallyEtale.of_isLocalization P.primeCompl
  refine (length_after_etale R A O S).le.trans (bound S ?_)
  change Irreducible (algebraMap O S (algebraMap A O (algebraMap R A p)))
  rw [← IsScalarTower.algebraMap_apply R A O, ← IsScalarTower.algebraMap_apply R O S,
    IsDiscreteValuationRing.irreducible_iff_uniformizer, ← h,
    (IsDiscreteValuationRing.irreducible_iff_uniformizer p).mp hp, Ideal.map_span,
    Set.image_singleton]

end NeronSmootheningBound

open NeronSmootheningBound in
theorem _root_.NeronModelInfra.exists_forall_smoothnessDefect_le_of_smooth_pullback_snd
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] [QuasiCompact f]
    (hK : Smooth (pullback.snd f (specGenericFibreInclusion R K))) :
    ∃ c : ℕ, ∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R
      R'],
      Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R' →
      ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f,
        smoothnessDefect f x.val ≤ c  := by
  classical
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let C := X.affineCover.finiteSubcover
  choose n bound using fun i => boundOpen K f hK (isAffineOpen_opensRange (C.f i))
  refine ⟨Finset.univ.sup n, fun S _ _ _ _ h a => ?_⟩
  obtain ⟨i, y, hy⟩ := C.exists_eq (a.val (closedPoint S))
  refine (bound i S h a ⟨y, hy⟩).trans ?_
  exact_mod_cast (Finset.le_sup (f := n) (Finset.mem_univ i))

end

end NeronModelInfra.SmootheningBounds
end

section

namespace NeronModelInfra

open CategoryTheory AlgebraicGeometry TensorProduct

universe u

private theorem chartClosure {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (S : Set X) :
    (fun z : U => hU.primeIdealOf z) '' {z : U | (z : X) ∈ closure S} =
      closure ((fun z : U => hU.primeIdealOf z) '' {z : U | (z : X) ∈ S}) := by
  let e := Scheme.homeoOfIso hU.isoSpec
  change e '' (Subtype.val ⁻¹' closure S) = closure (e '' (Subtype.val ⁻¹' S))
  erw [U.is_open'.isOpenMap_subtypeVal.preimage_closure_eq_closure_preimage continuous_subtypeVal,
    e.image_closure]
  rfl

/-- The equations of a family on an affine open are the sections of
the reduced ideal sheaf of its closure, even for a nonclosed family. -/
theorem chartVanishingIdeal {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (C : Set X) :
    PrimeSpectrum.vanishingIdeal ((fun z : U => hU.primeIdealOf z) '' {z : U | (z : X) ∈ C}) =
      (Scheme.IdealSheafData.vanishingIdeal ⟨closure C, isClosed_closure⟩).ideal ⟨U, hU⟩ := by
  rw [← PrimeSpectrum.vanishingIdeal_closure, ← chartClosure,
    Scheme.IdealSheafData.vanishingIdeal_ideal]
  congr 1
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    change hU.fromSpec (hU.primeIdealOf z) ∈ closure C
    rwa [hU.fromSpec_primeIdealOf]
  · intro hq
    have mem : hU.fromSpec q ∈ U := by
      change hU.fromSpec q ∈ (U : Set X)
      rw [← hU.range_fromSpec]
      exact ⟨q, rfl⟩
    exact ⟨⟨_, mem⟩, hq, hU.fromSpec.injective (hU.fromSpec_primeIdealOf _)⟩

private theorem residueChart {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) {U : X.Opens} (hU : IsAffineOpen U)
    {C : Set X} (special : ∀ y ∈ C, f y = IsLocalRing.closedPoint R) :
    let : Algebra R Γ(X, U) := f.sectionsAlgebra U
    let J := PrimeSpectrum.vanishingIdeal ((fun z : U => hU.primeIdealOf z) '' {z : U |
      (z : X) ∈ C})
    ∃ _ : Algebra (IsLocalRing.ResidueField R) (Γ(X, U) ⧸ J),
      IsScalarTower R (IsLocalRing.ResidueField R) (Γ(X, U) ⧸ J) := by
  intro alg J
  have vanish : ∀ r ∈ IsLocalRing.maximalIdeal R, algebraMap R (Γ(X, U) ⧸ J) r = 0 := by
    intro r hr
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq_zero_iff_mem]
    apply (PrimeSpectrum.mem_vanishingIdeal _ _).mpr
    rintro _ ⟨z, hz, rfl⟩
    have projection : Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, U))) = hU.fromSpec ≫ f :=
      Scheme.TwoAffineOpenCover.specMap_algebraMap_eq_fromSpec_comp f hU
    change r ∈ ((Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, U)))) (hU.primeIdealOf z)).asIdeal
    erw [projection, Scheme.Hom.comp_apply, hU.fromSpec_primeIdealOf, special _ hz]
    exact hr
  let i : Algebra (IsLocalRing.ResidueField R) (Γ(X, U) ⧸ J) :=
    (Ideal.Quotient.lift (IsLocalRing.maximalIdeal R) _ vanish).toAlgebra
  exact ⟨i, IsScalarTower.of_algebraMap_eq fun _ => rfl⟩

theorem isSmoothAt_and_mem_freeLocus_basicOpen_of_isSmoothAt_of_mem_freeLocus
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f]
    (C : Set X) (hC : ∀ y ∈ C, f y = IsLocalRing.closedPoint R)
    (U : X.Opens) (hU : IsAffineOpen U) (h : Γ(X, U)) (y : X) (hyU : y ∈ U) (hyh : y ∈
      X.basicOpen h) :
    let : Algebra R Γ(X, U) := f.sectionsAlgebra U
    let : Algebra R Γ(X, X.basicOpen h) := f.sectionsAlgebra (X.basicOpen h)
    let J : Ideal Γ(X, U) :=
      PrimeSpectrum.vanishingIdeal ((fun z : U => hU.primeIdealOf z) '' {z : U | (z : X) ∈ C})
    let J' : Ideal Γ(X, X.basicOpen h) :=
      PrimeSpectrum.vanishingIdeal ((fun z : X.basicOpen h => (hU.basicOpen h).primeIdealOf z) ''
        {z : X.basicOpen h | (z : X) ∈ C})
    (∀ (𝔮 : Ideal (Γ(X, U) ⧸ J)) [𝔮.IsPrime],
      𝔮.comap (Ideal.Quotient.mk J) = (hU.primeIdealOf ⟨y, hyU⟩).asIdeal →
      (∀ [Algebra (IsLocalRing.ResidueField R) (Γ(X, U) ⧸ J)]
        [IsScalarTower R (IsLocalRing.ResidueField R) (Γ(X, U) ⧸ J)],
        Algebra.IsSmoothAt (IsLocalRing.ResidueField R) 𝔮) ∧
      (⟨𝔮, ‹_›⟩ : PrimeSpectrum (Γ(X, U) ⧸ J)) ∈
        Module.freeLocus (Γ(X, U) ⧸ J) ((Γ(X, U) ⧸ J) ⊗[Γ(X, U)] Ω[Γ(X, U)⁄R])) →
    ∀ (𝔮' : Ideal (Γ(X, X.basicOpen h) ⧸ J')) [𝔮'.IsPrime],
      𝔮'.comap (Ideal.Quotient.mk J') = ((hU.basicOpen h).primeIdealOf ⟨y, hyh⟩).asIdeal →
      (∀ [Algebra (IsLocalRing.ResidueField R) (Γ(X, X.basicOpen h) ⧸ J')]
        [IsScalarTower R (IsLocalRing.ResidueField R) (Γ(X, X.basicOpen h) ⧸ J')],
        Algebra.IsSmoothAt (IsLocalRing.ResidueField R) 𝔮') ∧
      (⟨𝔮', ‹_›⟩ : PrimeSpectrum (Γ(X, X.basicOpen h) ⧸ J')) ∈
        Module.freeLocus (Γ(X, X.basicOpen h) ⧸ J')
          ((Γ(X, X.basicOpen h) ⧸ J') ⊗[Γ(X, X.basicOpen h)] Ω[Γ(X, X.basicOpen h)⁄R]) := by
  intro algA algV J I good q _ point
  let V := X.basicOpen h
  let A := Γ(X, U)
  let B := Γ(X, V)
  let ρ := algebraMap A B
  have : IsLocalization.Away h B := hU.isLocalization_basicOpen h
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun r =>
    (congrArg (fun g : CommRingCat.of R ⟶ B => g.hom r)
      (f.sectionsRingMap_comp_map (homOfLE (X.basicOpen_le h)).op)).symm
  have restriction : J.map ρ = I := by
    unfold I J
    rw [chartVanishingIdeal, chartVanishingIdeal]
    exact (Scheme.IdealSheafData.vanishingIdeal ⟨closure C, isClosed_closure⟩).map_ideal_basicOpen
      ⟨U, hU⟩ h
  have le := Ideal.map_le_iff_le_comap.mp restriction.le
  let ψ := Ideal.quotientMap I ρ le
  let : Algebra (A ⧸ J) (B ⧸ I) := ψ.toAlgebra
  have : IsScalarTower A (A ⧸ J) (B ⧸ I) := IsScalarTower.of_algebraMap_eq fun a => by
    change _ = Ideal.quotientMap I ρ le (Ideal.Quotient.mk J a)
    rw [Ideal.quotientMap_mk]
    rfl
  have atPoint : (q.comap ψ).comap (Ideal.Quotient.mk J) = (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := by
    unfold ψ
    rw [Ideal.comap_comap, Ideal.quotientMap_comp_mk le, ← Ideal.comap_comap, point]
    exact congrArg PrimeSpectrum.asIdeal (IsAffineOpen.comap_primeIdealOf_appLE (f := 𝟙 X)
      U hU V (hU.basicOpen h) (X.basicOpen_le h) hyh)
  obtain ⟨smooth, free⟩ := good _ atPoint
  constructor
  · intro alg tower
    obtain ⟨i, ti⟩ := residueChart f hU hC
    have : IsScalarTower (IsLocalRing.ResidueField R) (A ⧸ J) (B ⧸ I) :=
      IsScalarTower.of_algebraMap_eq fun x => by
        obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
        change algebraMap (IsLocalRing.ResidueField R) (B ⧸ I)
            (algebraMap R (IsLocalRing.ResidueField R) r) =
          algebraMap (A ⧸ J) (B ⧸ I) (algebraMap (IsLocalRing.ResidueField R) (A ⧸ J)
            (algebraMap R (IsLocalRing.ResidueField R) r))
        rw [← IsScalarTower.algebraMap_apply R (IsLocalRing.ResidueField R) (B ⧸ I),
          ← IsScalarTower.algebraMap_apply R (IsLocalRing.ResidueField R) (A ⧸ J),
          IsScalarTower.algebraMap_apply R A (A ⧸ J),
          ← IsScalarTower.algebraMap_apply A (A ⧸ J) (B ⧸ I),
          IsScalarTower.algebraMap_apply R B (B ⧸ I), IsScalarTower.algebraMap_apply R A B,
          ← IsScalarTower.algebraMap_apply A B (B ⧸ I)]
    have : IsLocalization.Away (Ideal.Quotient.mk J h) (B ⧸ I) := by
      have loc := IsLocalization.of_surjective (.powers h) B (Ideal.Quotient.mk J)
        Ideal.Quotient.mk_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
        (by ext a; rfl)
        (by rw [Ideal.mk_ker, Ideal.mk_ker, ← restriction])
      rwa [Submonoid.map_powers] at loc
    change (⟨q, ‹_›⟩ : PrimeSpectrum (B ⧸ I)) ∈ Algebra.smoothLocus (IsLocalRing.ResidueField R)
      (B ⧸ I)
    rw [← Algebra.smoothLocus_comap_of_isLocalization (R := IsLocalRing.ResidueField R)
      (Ideal.Quotient.mk J h)]
    exact @smooth i ti
  · have bc : IsBaseChange B (KaehlerDifferential.map R R A B) :=
      (isLocalizedModule_iff_isBaseChange (.powers h) B _).mp
        (KaehlerDifferential.isLocalizedModule_map R A B (.powers h))
    let e := (AlgebraTensorModule.cancelBaseChange A (A ⧸ J) (B ⧸ I) (B ⧸ I) Ω[A⁄R]).trans
      ((AlgebraTensorModule.cancelBaseChange A B (B ⧸ I) (B ⧸ I) Ω[A⁄R]).symm.trans
        (AlgebraTensorModule.congr (LinearEquiv.refl (B ⧸ I) (B ⧸ I)) bc.equiv))
    rw [← Module.freeLocus_congr e]
    exact Module.comap_freeLocus_le (Set.mem_preimage.mpr free)

end NeronModelInfra
end

section

namespace NeronModelInfra.SmootheningConormal

open TensorProduct KaehlerDifferential NeronModelInfra

universe u

theorem _root_.NeronModelInfra.le_sq_of_linearIndependent_tmul_D_of_forall_indexOne
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (π : R) (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π})
    {C A : Type u} [CommRing C] [CommRing A] [Algebra R C] [Algebra R A] [Algebra C A]
      [IsScalarTower R C A]
    (_hsurj : Function.Surjective (algebraMap C A))
    {n : ℕ} (z : Fin n → C)
    (hIJ : RingHom.ker (algebraMap C A) ≤ Ideal.span (insert (algebraMap R C π) (Set.range z)))
    (hlin : LinearIndependent (C ⧸ Ideal.span (insert (algebraMap R C π) (Set.range z)))
      fun j : Fin n => (1 : C ⧸ Ideal.span (insert (algebraMap R C π) (Set.range z))) ⊗ₜ[C]
        D R A (algebraMap C A (z j)))
    (hN : ∀ g : C,
      (∀ (R'' : Type u) [CommRing R''] [IsDomain R''] [IsDiscreteValuationRing R''] [Algebra R R'']
        [IsLocalHom (algebraMap R R'')], IsIndexOneExtension R R'' →
        ∀ c : C →ₐ[R] R'', RingHom.ker (algebraMap C A) ≤ RingHom.ker c.toRingHom →
          Ideal.span (insert (algebraMap R C π) (Set.range z)) ≤ (IsLocalRing.maximalIdeal
            R'').comap c →
          g ∈ (IsLocalRing.maximalIdeal R'').comap c) →
      g ∈ Ideal.span (insert (algebraMap R C π) (Set.range z))) :
    RingHom.ker (algebraMap C A) ≤ Ideal.span (insert (algebraMap R C π) (Set.range z)) ^ 2 := by
  let t := algebraMap R C π
  let J := Ideal.span (insert t (Set.range z))
  let φ := algebraMap C A
  let ι := TensorProduct.mk C (C ⧸ J) Ω[A⁄R] 1
  have reduce (a : C) (v : Ω[A⁄R]) :
      ι (φ a • v) = Ideal.Quotient.mk J a • ι v := by
    rw [algebraMap_smul, map_smul]
    exact (IsScalarTower.algebraMap_smul (C ⧸ J) a (ι v)).symm
  have product (a b : C) (hb : b ∈ J) :
      ι (D R A (φ (a * b))) = Ideal.Quotient.mk J a • ι (D R A (φ b)) := by
    rw [map_mul, Derivation.leibniz, map_add, reduce, reduce,
      Ideal.Quotient.eq_zero_iff_mem.mpr hb, zero_smul, add_zero]
  have ht : t ∈ J := Ideal.subset_span (Set.mem_insert _ _)
  have hz (j) : z j ∈ J := Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  intro x hx
  have decomp := hIJ hx
  rw [Ideal.mem_span_insert] at decomp
  obtain ⟨b, y, hy, eq⟩ := decomp
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hy
  have lin : ∑ j, Ideal.Quotient.mk J (a j) • ι (D R A (φ (z j))) = 0 := by
    have zero : ι (D R A (φ x)) = 0 := by rw [show φ x = 0 from hx, map_zero, map_zero]
    have dt : D R A (φ t) = 0 := by
      unfold φ t
      rw [← IsScalarTower.algebraMap_apply R C A, Derivation.map_algebraMap]
    rw [eq, ← ha, map_add, map_add, map_add, product b _ ht, dt, map_zero,
      smul_zero, zero_add, map_sum, map_sum, map_sum] at zero
    exact (Finset.sum_congr rfl fun j _ => (product (a j) (z j) (hz j)).symm).trans zero
  have square : y ∈ J ^ 2 := by
    rw [← ha, pow_two]
    apply Ideal.sum_mem
    intro j _
    exact Ideal.mul_mem_mul
      (Ideal.Quotient.eq_zero_iff_mem.mp
        (Fintype.linearIndependent_iff.mp hlin (fun j => Ideal.Quotient.mk J (a j)) lin j))
      (hz j)
  have coeff : b ∈ J := by
    refine hN b fun S _ _ _ _ _ index c ker center => ?_
    have gen : IsLocalRing.maximalIdeal S = Ideal.span {algebraMap R S π} := by
      rw [← index.map_maximalIdeal, hπ, Ideal.map_span, Set.image_singleton]
    have nz := ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr gen).ne_zero
    have vanishes : c (b * t) ∈ IsLocalRing.maximalIdeal S ^ 2 := by
      have cy : c y ∈ IsLocalRing.maximalIdeal S ^ 2 :=
        ((Ideal.pow_right_mono center 2).trans (Ideal.le_comap_pow _ 2)) square
      have sum : c (b * t) + c y = 0 := by rw [← map_add, ← eq]; exact ker hx
      rw [eq_neg_of_add_eq_zero_left sum]
      exact Submodule.neg_mem _ cy
    rw [map_mul, show c t = algebraMap R S π from c.commutes π, gen, pow_two,
      Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton] at vanishes
    rw [Ideal.mem_comap, gen, Ideal.mem_span_singleton]
    rw [mul_comm (c b)] at vanishes
    exact (mul_dvd_mul_iff_left nz).mp vanishes
  rw [eq]
  apply Ideal.add_mem _ _ square
  rw [pow_two]
  exact Ideal.mul_mem_mul coeff ht

end NeronModelInfra.SmootheningConormal
end

section

namespace NeronModelInfra

open CategoryTheory AlgebraicGeometry

universe u

private theorem indexOneCoordinates
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) {U : X.Opens} (hU : IsAffineOpen U)
    {S : Set X} (hS : ∀ s ∈ S, ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B)
      (_ : IsDiscreteValuationRing B) (_ : Algebra R B) (_ : IsLocalHom (algebraMap R B))
      (_ : IsIndexOneExtension R B)
      (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R B))) f),
      x.val (IsLocalRing.closedPoint B) = s)
    {p : PrimeSpectrum Γ(X,
      U)} (hp : p ∈ (fun z : U => hU.primeIdealOf z) '' {z : U | (z : X) ∈ S}) :
    let : Algebra R Γ(X, U) := f.sectionsAlgebra U
    ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (_ : IsDiscreteValuationRing B)
      (_ : Algebra R B) (_ : IsLocalHom (algebraMap R B)) (_ : IsIndexOneExtension R B)
      (c : Γ(X, U) →ₐ[R] B), (IsLocalRing.maximalIdeal B).comap c = p.asIdeal := by
  intro alg
  obtain ⟨z, hz, rfl⟩ := hp
  obtain ⟨B, _, _, _, _, _, index, x, hx⟩ := hS z hz
  have mem : x.val (IsLocalRing.closedPoint B) ∈ U := by rw [hx]; exact z.property
  obtain ⟨c, eq⟩ := exists_algHom_comap_maximalIdeal_eq_primeIdealOf_of_apply_closedPoint_mem
    f B x U hU mem
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, index, c,
    ?_⟩
  rw [show (⟨x.val (IsLocalRing.closedPoint B), mem⟩ : U) = z from Subtype.ext hx] at eq
  exact eq

theorem mem_vanishingIdeal_closure_of_forall_indexOne_algHom
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (S : Set X)
    (hS : ∀ s ∈ S, ∃ (R' : Type u) (_ : CommRing R') (_ : IsDomain R') (_ :
      IsDiscreteValuationRing R') (_ : Algebra R R')
      (_ : IsLocalHom (algebraMap R R')) (_ : IsIndexOneExtension R R')
      (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f), x.val
        (IsLocalRing.closedPoint R') = s)
    (U : X.Opens) (hU : IsAffineOpen U) :
    let : Algebra R Γ(X, U) := f.sectionsAlgebra U
    let J : Ideal Γ(X, U) :=
      PrimeSpectrum.vanishingIdeal ((fun y : U => hU.primeIdealOf y) '' {y : U | (y : X) ∈
        closure S})
    ∀ g : Γ(X, U),
      (∀ (R'' : Type u) [CommRing R''] [IsDomain R''] [IsDiscreteValuationRing R''] [Algebra R R'']
        [IsLocalHom (algebraMap R R'')], IsIndexOneExtension R R'' →
        ∀ c : Γ(X, U) →ₐ[R] R'', J ≤ (IsLocalRing.maximalIdeal R'').comap c →
          g ∈ (IsLocalRing.maximalIdeal R'').comap c) → g ∈ J := by
  intro algA J g hg
  unfold J
  rw [chartClosure, PrimeSpectrum.vanishingIdeal_closure, PrimeSpectrum.mem_vanishingIdeal]
  intro p hp
  obtain ⟨B, _, _, _, _, _, index, c, eq⟩ := indexOneCoordinates f hU hS hp
  rw [← eq]
  refine hg B index c ?_
  rw [eq]
  intro a ha
  unfold J at ha
  rw [chartClosure, PrimeSpectrum.vanishingIdeal_closure, PrimeSpectrum.mem_vanishingIdeal] at ha
  exact ha p hp

end NeronModelInfra
end

section

namespace NeronModelInfra

open CategoryTheory AlgebraicGeometry TensorProduct

universe u

/-- Every algebra homomorphism to a field furnishes a point whose residue
field embeds into that field. -/
private theorem residueAtKernel {k A L : Type u} [Field k] [CommRing A] [Field L]
    [Algebra k A] [Algebra k L] (φ : A →ₐ[k] L) :
    letI : (RingHom.ker φ.toRingHom).IsPrime := RingHom.ker_isPrime φ.toRingHom
    Nonempty ((RingHom.ker φ.toRingHom).ResidueField →ₐ[k] L) := by
  have : (RingHom.ker φ.toRingHom).IsPrime := RingHom.ker_isPrime φ.toRingHom
  refine ⟨Ideal.ResidueField.liftₐ (RingHom.ker φ.toRingHom) φ le_rfl ?_⟩
  intro x hx
  rw [Submonoid.mem_comap, IsUnit.mem_submonoid_iff]
  exact isUnit_iff_ne_zero.mpr fun h => hx h

theorem exists_opens_inter_closure_eq_setOf_isSmoothAt_and_mem_freeLocus
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] (S : Set X)
    (hS : ∀ s ∈ S, ∃ (R' : Type u) (_ : CommRing R') (_ : IsDomain R') (_ :
      IsDiscreteValuationRing R') (_ : Algebra R R')
      (_ : IsLocalHom (algebraMap R R')) (_ : IsIndexOneExtension R R')
      (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) f), x.val
        (IsLocalRing.closedPoint R') = s)
    (hSk : ∀ s ∈ S, f s = IsLocalRing.closedPoint R)
    (U : X.Opens) (hU : IsAffineOpen U) :
    let : Algebra R Γ(X, U) := f.sectionsAlgebra U
    let J : Ideal Γ(X, U) :=
      PrimeSpectrum.vanishingIdeal ((fun z : U => hU.primeIdealOf z) '' {z : U | (z : X) ∈
        closure S})
    ∃ W : X.Opens, (W : Set X) ⊆ U ∧
      ((closure S ∩ (U : Set X)).Nonempty → (closure S ∩ (W : Set X)).Nonempty) ∧
      ∀ (y : X) (hyU : y ∈ U), y ∈ closure S →
        (y ∈ W ↔
          ∀ (𝔮 : Ideal (Γ(X, U) ⧸ J)) [𝔮.IsPrime],
            𝔮.comap (Ideal.Quotient.mk J) = (hU.primeIdealOf ⟨y, hyU⟩).asIdeal →
            (∀ [Algebra (IsLocalRing.ResidueField R) (Γ(X, U) ⧸ J)]
              [IsScalarTower R (IsLocalRing.ResidueField R) (Γ(X, U) ⧸ J)],
              Algebra.IsSmoothAt (IsLocalRing.ResidueField R) 𝔮) ∧
            (⟨𝔮, ‹_›⟩ : PrimeSpectrum (Γ(X, U) ⧸ J)) ∈
              Module.freeLocus (Γ(X, U) ⧸ J) ((Γ(X, U) ⧸ J) ⊗[Γ(X, U)] Ω[Γ(X, U)⁄R])) := by
  intro iRA J
  let A := Γ(X, U)
  let B := A ⧸ J
  let k := IsLocalRing.ResidueField R
  have special : ∀ x ∈ closure S, f x = IsLocalRing.closedPoint R := by
    exact fun x hx => closure_minimal (t := f ⁻¹' {IsLocalRing.closedPoint R})
      (fun s hs => hSk s hs)
      ((IsLocalRing.isClosed_singleton_closedPoint (R := R)).preimage f.continuous) hx
  obtain ⟨i, ti⟩ := residueChart f hU special
  have ft : Algebra.FiniteType R A :=
    SchemeTheory.LocalGeometry.SmoothnessDefect.finiteType_sectionsAlgebra f U hU
  have : Algebra.FinitePresentation R A := Algebra.FinitePresentation.of_finiteType.mp ft
  have : Algebra.FiniteType R B := inferInstance
  have : Algebra.FiniteType k B := Algebra.FiniteType.of_restrictScalars_finiteType R _ _
  have : IsReduced B := (Ideal.isRadical_iff_quotient_reduced J).mp
    (PrimeSpectrum.isRadical_vanishingIdeal _)
  let tests : Set (PrimeSpectrum B) := {p | ∃ (L : Type u) (_ : Field L) (_ : Algebra k L),
    Algebra.FormallySmooth k L ∧ Nonempty (p.asIdeal.ResidueField →ₐ[k] L)}
  have detect (b : B) (hb : ∀ p ∈ tests, b ∈ p.asIdeal) : b = 0 := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply mem_vanishingIdeal_closure_of_forall_indexOne_algHom f S hS U hU a
    intro D _ _ _ _ _ index c hc
    let ψ := Ideal.Quotient.lift J ((IsLocalRing.residue D).comp c.toRingHom)
      (fun x hx => (IsLocalRing.residue_eq_zero_iff (c x)).mpr (hc hx))
    let φ : B →ₐ[k] IsLocalRing.ResidueField D :=
      { toRingHom := ψ
        commutes' := fun x => by
          obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
          change ψ (algebraMap k B (algebraMap R k r)) = _
          rw [← IsScalarTower.algebraMap_apply R k B, ← Ideal.Quotient.mk_algebraMap]
          change IsLocalRing.residue D (c (algebraMap R A r)) = _
          rw [c.commutes, IsLocalRing.ResidueField.algebraMap_residue] }
    have test : (⟨RingHom.ker φ.toRingHom, RingHom.ker_isPrime _⟩ : PrimeSpectrum B) ∈ tests :=
      ⟨IsLocalRing.ResidueField D, inferInstance, inferInstance,
        index.formallySmooth_residueField, residueAtKernel φ⟩
    exact (IsLocalRing.residue_eq_zero_iff (c a)).mp (hb _ test)
  obtain ⟨opn, generic⟩ :=
    Algebra.isOpen_setOf_isSmoothAt_and_mem_freeLocus_and_minimalPrimes_subset
      (k := k) Ω[A⁄R] J tests detect (fun _ ht => ht)
  let q := PrimeSpectrum.comap (Ideal.Quotient.mk J)
  obtain ⟨V, hV, eq⟩ := (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _
    Ideal.Quotient.mk_surjective).isInducing.isOpen_iff.mp opn
  let W := hU.fromSpec ''ᵁ ⟨V, hV⟩
  have support : Set.range q = hU.fromSpec ⁻¹' closure S := by
    unfold q
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    have ideal : J = PrimeSpectrum.vanishingIdeal (hU.fromSpec ⁻¹' closure S) := by
      unfold J
      have idem : (⟨closure (closure S), isClosed_closure⟩ : TopologicalSpace.Closeds X) =
          ⟨closure S, isClosed_closure⟩ := TopologicalSpace.Closeds.ext isClosed_closure.closure_eq
      rw [chartVanishingIdeal, idem]
      exact Scheme.IdealSheafData.vanishingIdeal_ideal _ _
    erw [ideal, PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
      (isClosed_closure.preimage hU.fromSpec.continuous).closure_eq]
  have overChart (y : X) (hy : y ∈ U) (hs : y ∈ closure S) :
      hU.primeIdealOf ⟨y, hy⟩ ∈ Set.range q := by
    rw [support]
    change hU.fromSpec (hU.primeIdealOf ⟨y, hy⟩) ∈ closure S
    rwa [hU.fromSpec_primeIdealOf]
  refine ⟨W, ?_, ?_, ?_⟩
  · rintro _ ⟨p, _, rfl⟩
    change hU.fromSpec _ ∈ (U : Set X)
    rw [← hU.range_fromSpec]
    exact ⟨_, rfl⟩
  · rintro ⟨x, hx, hu⟩
    obtain ⟨p, _⟩ := overChart x hu hx
    obtain ⟨m, hm, -⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal B)) (J := p.asIdeal) bot_le
    let t : PrimeSpectrum B := ⟨m, hm.1.1⟩
    exact ⟨hU.fromSpec (q t), support.le ⟨t, rfl⟩,
      q t, (Set.ext_iff.mp eq t).mpr (generic t hm), rfl⟩
  · intro y hy hs
    obtain ⟨p, hp⟩ := overChart y hy hs
    constructor
    · intro mem m prime em
      let t : PrimeSpectrum B := ⟨m, prime⟩
      have image : q t = hU.primeIdealOf ⟨y, hy⟩ := PrimeSpectrum.ext em
      have ht : q t ∈ V := by
        apply (hU.fromSpec.apply_mem_image_iff (U := ⟨V, hV⟩) (x := q t)).mp
        rwa [image, hU.fromSpec_primeIdealOf]
      obtain ⟨sm, fr⟩ := (Set.ext_iff.mp eq t).mp ht
      refine ⟨?_, fr⟩
      intro j tj
      have same : j = i := Algebra.algebra_ext _ _ fun x => by
        obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
        exact ((@IsScalarTower.algebraMap_apply R k B _ _ _ _ j _ tj r).symm.trans
          (@IsScalarTower.algebraMap_apply R k B _ _ _ _ i _ ti r))
      rw [same]
      exact sm
    · intro all
      obtain ⟨sm, fr⟩ := all p.asIdeal (congrArg PrimeSpectrum.asIdeal hp)
      exact ⟨q p, (Set.ext_iff.mp eq p).mpr ⟨@sm i ti,
        fr⟩, by rw [hp]; exact hU.fromSpec_primeIdealOf _⟩

end NeronModelInfra
end
