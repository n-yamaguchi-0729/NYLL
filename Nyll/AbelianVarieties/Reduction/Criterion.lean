/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeDoubledLineRepresentable
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Tactic.Ring
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.AbelianSchemeSchemeHomOverCompMulEqMul
public import Nyll.AbelianVarieties.Geometry.ProperSubgroups
public import Nyll.AbelianVarieties.Geometry.Subgroups
public import Nyll.AbelianVarieties.Geometry.Torsion.Bounds
public import Nyll.AbelianVarieties.NeronModels.MappingProperty
public import Nyll.AbelianVarieties.Reduction.Inertia
public import Nyll.AbelianVarieties.Reduction.TorsionSpecialization
public import Nyll.SchemeTheory.Morphisms.PropernessCriteria
public import Nyll.AbelianVarieties.Basic
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.GeometricallyConnectedIdentityComponent
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawSmoothOfRelativeDimension
public import Nyll.AbelianVarieties.NeronModels.Basic

import Nyll.AbelianVarieties.NeronModels.Density

/-! # A torsion growth criterion for good reduction

The open subgroup above the identity component has connected generic and
special fibres. Properness of its special fibre thus gives an abelian model.
The competing bound for a nonproper identity component is incompatible
with the number of fixed torsion points at a single suitably chosen level.
-/

@[expose] public section

namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open AbelianVarieties.NOSProofs.ChevalleyAssembly.Assembly
  (geometricallyConnected_of_connectedSpace)
open AbelianVarieties.NOSProofs.AssociativityRestriction.PartialMultiplication
  (specGenericFibreInclusion_ne_closedPoint)

universe u

private theorem connectedAfterTower {X S : Scheme.{u}} (f : X ⟶ S) {k E : Type u}
    [Field k] [Field E] (i : Spec (.of k) ⟶ S) (a : Spec (.of E) ⟶ Spec (.of k))
    [GeometricallyConnected (pullback.snd f i)] : ConnectedSpace ↥(pullback f (a ≫ i)) :=
  (pullbackLeftPullbackSndIso f i a).hom.homeomorph.connectedSpace_iff.mp
    (pullback_of_geometrically (GeometricallyConnected.geometrically_connectedSpace
      (f := pullback.snd f i)) E a)

/-- A field-valued point of a DVR factors through one of its two canonical fields. -/
private theorem connectedFromFibres {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    [GeometricallyConnected (pullback.snd f (specGenericFibreInclusion R K))]
    [GeometricallyConnected
      (pullback.snd f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))] :
    GeometricallyConnected f := by
  rw [geometricallyConnected_iff, geometrically_iff_of_isClosedUnderIsomorphisms]
  intro E _ y
  obtain ⟨φ, rfl⟩ := Spec.map_surjective y
  by_cases h : RingHom.ker φ.hom = ⊥
  · have inj := (RingHom.injective_iff_ker_eq_bot φ.hom).mpr h
    let a : K →+* E := IsFractionRing.lift inj
    have factor : a.comp (algebraMap R K) = φ.hom :=
      RingHom.ext fun r => IsFractionRing.lift_algebraMap inj r
    have eq : Spec.map φ = Spec.map (CommRingCat.ofHom a) ≫ specGenericFibreInclusion R K := by
      rw [specGenericFibreInclusion_eq, ← Spec.map_comp, ← CommRingCat.ofHom_comp, factor]
      rfl
    rw [eq]
    exact connectedAfterTower f _ _
  · have hm := (RingHom.ker_isPrime φ.hom).isMaximal h
    let a : IsLocalRing.ResidueField R →+* E :=
      Ideal.Quotient.lift (IsLocalRing.maximalIdeal R) φ.hom
        (fun _ hr => (IsLocalRing.eq_maximalIdeal hm).symm.le hr)
    have eq : Spec.map φ =
        Spec.map (CommRingCat.ofHom a) ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) := by
      rw [← Spec.map_comp]
      rfl
    rw [eq]
    exact connectedAfterTower f _ _

private theorem connectedOpenFibre {R E : Type u} [CommRing R] [Field E]
    {B U : Scheme.{u}} (g : B ⟶ Spec (.of R)) (i : U ⟶ B) [IsOpenImmersion i]
    (a : Spec (.of E) ⟶ Spec (.of R))
    (hc : _root_.IsConnected (pullback.fst g a ⁻¹' Set.range i)) :
    ConnectedSpace ↥(pullback (i ≫ g) a) := by
  let j := fibreRestrictAlong a g (i ≫ g) ⟨i, rfl⟩
  have hj : IsOpenImmersion j.val :=
    MorphismProperty.of_isPullback (fibreRestrictAlong_cartesian a g (i ≫ g) ⟨i, rfl⟩).flip
      (inferInstanceAs (IsOpenImmersion i))
  apply j.val.isOpenEmbedding.isEmbedding.toHomeomorph.connectedSpace_iff.mpr
  apply isConnected_iff_connectedSpace.mp
  have hr := Stacks.Hilbert.DoubledLine.range_fst_of_isPullback
    (fibreRestrictAlong_cartesian a g (i ≫ g) ⟨i, rfl⟩)
  change _root_.IsConnected (Set.range (fibreRestrictAlong a g (i ≫ g) ⟨i, rfl⟩).val)
  rw [hr]
  exact hc

open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs in
open AbelianSchemePropertyBundle_schemeHomOverComp_mul_eq_mul_of_schemeHomOverComp_one_eq_one in
open H2bHomExt (connectedSpace_of_bundle) in
theorem abelianScheme_of_neronModel_of_proper_fibres
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} (LB : RelativeGroupLaw R g)
    (hN : NeronModelPropertyBundle R K g)
    (hBK : AbelianSchemePropertyBundle K (pullback.snd g (specGenericFibreInclusion R K)))
    (hproper : ∀ (G₀ : Scheme.{u})
        (i : G₀ ⟶ pullback g (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))
        [IsOpenImmersion i],
        Set.range i =
          connectedComponent
            (((LB.baseChange (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))).one
                (𝟙 (Spec (CommRingCat.of (IsLocalRing.ResidueField R))))).val
              (IsLocalRing.closedPoint (IsLocalRing.ResidueField R))) →
        IsProper (i ≫ pullback.snd g (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))) :
    AbelianSchemePropertyBundle R g := by
  have : Smooth g := hN.smooth
  have : LocallyOfFiniteType g := hN.locallyOfFiniteType
  have : IsSeparated g := hN.separated
  have : QuasiCompact g := hN.quasiCompact
  have : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian g
  let s := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let η := specGenericFibreInclusion R K
  have : IsClosedImmersion s :=
    IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
  obtain ⟨U, i, G, hi, _, special, away, _, _⟩ :=
    exists_isOpenImmersion_preimage_range_eq_connectedComponent_of_isClosedImmersion LB s
  have : ConnectedSpace ↥(pullback g η) := connectedSpace_of_bundle hBK
  have : ConnectedSpace ↥(pullback (i ≫ g) s) :=
    connectedOpenFibre g i s (by rw [special]; exact isConnected_connectedComponent)
  have : ConnectedSpace ↥(pullback (i ≫ g) η) := by
    apply connectedOpenFibre
    suffices full : pullback.fst g η ⁻¹' Set.range i = Set.univ by
      rw [full]
      exact connectedSpace_iff_univ.mp inferInstance
    apply Set.eq_univ_of_forall
    intro z
    apply away
    change pullback.fst g η z ∉ Set.range (pullback.fst g s)
    rw [Scheme.Pullback.range_fst]
    rintro ⟨w, hw⟩
    have hs : s w = IsLocalRing.closedPoint R := by
      rw [Subsingleton.elim w (IsLocalRing.closedPoint (IsLocalRing.ResidueField R))]
      exact IsLocalRing.comap_closedPoint (IsLocalRing.residue R)
    apply specGenericFibreInclusion_ne_closedPoint R K (pullback.snd g η z)
    exact (congrArg (fun m : pullback g η ⟶ Spec (.of R) => m z)
      (pullback.condition (f := g) (g := η))).symm.trans
      (hw.symm.trans hs)
  have : GeometricallyConnected (pullback.snd (i ≫ g) s) :=
    geometricallyConnected_of_connectedSpace (G.baseChange s)
  have : GeometricallyConnected (pullback.snd (i ≫ g) η) :=
    geometricallyConnected_of_connectedSpace (G.baseChange η)
  have : GeometricallyConnected (i ≫ g) := connectedFromFibres K (i ≫ g)
  let j := fibreRestrictAlong s g (i ≫ g) ⟨i, rfl⟩
  have : IsOpenImmersion j.val :=
    MorphismProperty.of_isPullback (fibreRestrictAlong_cartesian s g (i ≫ g) ⟨i, rfl⟩).flip hi
  have : IsProper (pullback.snd (i ≫ g) s) := by
    rw [← j.property]
    apply hproper
    exact (Stacks.Hilbert.DoubledLine.range_fst_of_isPullback
      (fibreRestrictAlong_cartesian s g (i ≫ g) ⟨i, rfl⟩)).trans special
  have proper :=
    AlgebraicGeometry.isProper_of_isProper_pullback_snd_of_geometricallyConnected_of_isLocalRing
      (i ≫ g) (G.one (𝟙 _)).val (G.one (𝟙 _)).property s
  have model : AbelianSchemePropertyBundle R (i ≫ g) :=
    { smooth := inferInstance
      proper := proper
      connectedFibres := fun x => (i ≫ g).isConnected_preimage_singleton x
      hasGroupLaw := ⟨G⟩ }
  exact (NeronModelPropertyBundle.isIso_and_abelianSchemePropertyBundle_of_isOpenImmersion
    K hN i rfl model).2

private theorem growthGap {ℓ d c : ℕ} (hℓ : 2 ≤ ℓ) (hd : 0 < d) :
    c * (ℓ ^ c) ^ (2 * d - 1) < ℓ ^ (2 * d * c) := by
  have step : 2 * d - 1 + 1 = 2 * d := by omega
  have exp : 2 * d * c = c * (2 * d - 1) + c := by
    rw [mul_comm (2 * d)]
    exact (congrArg (c * ·) step.symm).trans (Nat.mul_succ c _)
  conv_rhs => rw [exp, pow_add, mul_comm]
  rw [← pow_mul]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_self (by omega)) (pow_pos (by omega) _)

theorem abelianScheme_of_neronModel_of_fixed_torsion
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} (LB : RelativeGroupLaw R g)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t g),
      LB.mul t x y = LB.mul t y x)
    (hN : NeronModelPropertyBundle R K g)
    (hBK : AbelianSchemePropertyBundle K (pullback.snd g (specGenericFibreInclusion R K)))
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓu : IsUnit (ℓ : R))
    (hunr : ∀ (A : ValuationSubring (AlgebraicClosure K)),
      (∀ r : R, algebraMap R (AlgebraicClosure K) r ∈ A) →
      ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, σ ∈ A.inertiaSubgroupIn K →
      ∀ (v : ℕ) (x : SchemeHomOver
          (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
          (pullback.snd g (specGenericFibreInclusion R K))),
        (LB.genericFibre K).IsTorsionPoint
            (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) (ℓ ^ v) x →
          Spec.map (CommRingCat.ofHom (σ : AlgebraicClosure K →+* AlgebraicClosure K)) ≫ x.val =
            x.val) :
    AbelianSchemePropertyBundle R g := by
  have : Smooth g := hN.smooth
  have : LocallyOfFiniteType g := hN.locallyOfFiniteType
  have : IsSeparated g := hN.separated
  have : QuasiCompact g := hN.quasiCompact
  let k := IsLocalRing.ResidueField R
  let E := AlgebraicClosure k
  let s := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  obtain ⟨d, hd⟩ := exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing LB
  have bc : MorphismProperty.IsStableUnderBaseChange
      (fun {X Y : Scheme.{u}} (m : X ⟶ Y) => SmoothOfRelativeDimension d m) :=
    smoothOfRelativeDimension_isStableUnderBaseChange d
  have : SmoothOfRelativeDimension d (pullback.snd g s) :=
    bc.of_isPullback (IsPullback.of_hasPullback g s) hd
  have : SmoothOfRelativeDimension d (pullback.snd g (specGenericFibreInclusion R K)) :=
    bc.of_isPullback (IsPullback.of_hasPullback g (specGenericFibreInclusion R K)) hd
  apply abelianScheme_of_neronModel_of_proper_fibres K LB hN hBK
  have comm : (LB.baseChange s).IsCommutative :=
    IsCommutative.baseChange s (fun t x y => hcomm t x y)
  refine (forall_isProper_or_exists_natCard_isTorsionPoint_le_mul_pow
    k (pullback.snd g s) (LB.baseChange s) comm d E).resolve_right ?_
  rintro ⟨positive, c, bound⟩
  have nonzero : ((ℓ ^ c : ℕ) : k) ≠ 0 := by
    simpa only [map_natCast, Nat.cast_pow] using ((hℓu.map (algebraMap R k)).pow c).ne_zero
  obtain ⟨finite, upper⟩ := bound (ℓ ^ c) nonzero
  have vanish : ∀ r ∈ IsLocalRing.maximalIdeal R, algebraMap R E r = 0 := by
    intro r hr
    rw [IsScalarTower.algebraMap_apply R k E, IsLocalRing.ResidueField.algebraMap_eq,
      (IsLocalRing.residue_eq_zero_iff r).mpr hr, map_zero]
  obtain ⟨a, ha⟩ :=
    exists_injective_isTorsionPoint_of_neronModelPropertyBundle_of_forall_specMap_comp_eq_self
      K LB hcomm hN hBK d ℓ hℓu hunr E vanish c
  let t := Spec.map (CommRingCat.ofHom (algebraMap k E))
  have comp : t ≫ s = Spec.map (CommRingCat.ofHom (algebraMap R E)) := by
    unfold t s
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, IsScalarTower.algebraMap_eq R k E,
      IsLocalRing.ResidueField.algebraMap_eq]
  let e := (torsionEquivBaseChange s LB t (ℓ ^ c)).trans (torsionEquivOfEq LB comp (ℓ ^ c))
  have : Finite {x : SchemeHomOver t (baseChangeStr s g) //
      (LB.baseChange s).IsTorsionPoint t (ℓ ^ c) x} := finite
  have lower := Nat.card_le_card_of_injective (e.symm ∘ a) (e.symm.injective.comp ha)
  rw [Nat.card_fin] at lower
  exact (growthGap (c := c) hℓ.two_le positive).not_ge (lower.trans upper)

end GoodReductionJacobian.RelativeGroupLaw
