/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import Nyll.AlgebraicCurves.Geometry.Picard.Representability.IsLFPSurjPicardZeroPresheaf

import Nyll.SchemeTheory.Modules.Functoriality.PullbackSections
import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.TwoAffineCoverFibreLinearEquivSectionsOf

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Tactic.CategoryTheory.Reassoc
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.NoetherianSpace
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf
public import Nyll.SchemeTheory.CategoryTheory.OverTotalPresheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.RelEffCartierDivTwist2
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.RelEffCartierDivFunctor
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModuleMaps
public import Nyll.SchemeTheory.Modules.Invertible.Rigidify
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.InvertibleSectionIdeal
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.InvertibleISupportedIn
public import Nyll.JacobianVarieties.Picard.Cohomology.PullbackSectionTwistIso
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.TwistModulePullbackIsoPullbackSupportedIn
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.InvertibleTwistModulePullbackIsoSupportedIn
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.SupportedInIEqMul
public import Nyll.JacobianVarieties.Picard.Divisors.RelativeDivisorSupportedInTwistModuleIso
public import Nyll.JacobianVarieties.Picard.Divisors.RelativeDivisorEqPullbackTwistModuleIsoSupportedIn
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.OpensRangeSubsetIffSubsingletonH1Fibre
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealIsoPullbackModuleComparison
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPow
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.SchemeTheory.Sheaves.IdealSheafComap
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealMulLeftCancel

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPresheaf

/-! # Open Picard charts by restriction of the classifying family -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard

namespace SupportedChart

variable {R : Type u} [CommRing R] {C T V Y : Scheme.{u}} {c : C ⟶ Spec (.of R)}
  {ε : SchemeHomOver (𝟙 _) c} {t : T ⟶ Spec (.of R)} {v : V ⟶ Spec (.of R)}
  {y : Y ⟶ Spec (.of R)}

/-- A predicate tested at field-valued points. -/
abbrev Test (c : C ⟶ Spec (.of R)) (ε : SchemeHomOver (𝟙 _) c) :=
  ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)), RigidifiedLineBundle c ε t →
    ∀ {k : Type u} [Field k], (Spec (.of k) ⟶ T) → Prop

/-- The predicate holds on every field fibre. -/
def AllFibres (P : Test c ε) (L : RigidifiedLineBundle c ε t) : Prop :=
  ∀ (k : Type u) [Field k] (s : Spec (.of k) ⟶ T), P t L s

/-- The test is invariant under pullback and isomorphism. -/
def Stable (P : Test c ε) : Prop :=
  ∀ {T V : Scheme.{u}} {t : T ⟶ Spec (.of R)} {v : V ⟶ Spec (.of R)}
    (ψ : SchemeHomOver v t) (L : RigidifiedLineBundle c ε t) (N : RigidifiedLineBundle c ε v),
    Nonempty (N.L ≅ (L.pullbackAlong ψ).L) →
    ∀ {k : Type u} [Field k] (s : Spec (.of k) ⟶ V), P v N s ↔ P t L (s ≫ ψ.val)

/-- The open subset represents the test on field-valued points. -/
def Locus (P : Test c ε) (L : RigidifiedLineBundle c ε t) (W : T.Opens) : Prop :=
  ∀ (k : Type u) [Field k] (s : Spec (.of k) ⟶ T), Set.range ⇑s ⊆ (W : Set T) ↔ P t L s

private theorem rangeCriterion (ψ : V ⟶ T) (W : T.Opens) :
    Set.range ⇑ψ ⊆ (W : Set T) ↔
      ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (.of k) ⟶ V),
        Set.range ⇑(s ≫ ψ) ⊆ (W : Set T) := by
  constructor
  · rintro h k _ _ s _ ⟨z, rfl⟩
    exact h ⟨s z, rfl⟩
  intro h
  rintro _ ⟨z, rfl⟩
  classical
  let K := AlgebraicClosure (V.residueField z)
  let s := Spec.map (CommRingCat.ofHom (algebraMap (V.residueField z) K)) ≫
    V.fromSpecResidueField z
  exact h K s ⟨IsLocalRing.closedPoint K, congrArg ψ
    (show s (IsLocalRing.closedPoint K) = z from V.fromSpecResidueField_apply z _)⟩

theorem Locus.along {P : Test c ε} {L : RigidifiedLineBundle c ε t} {W : T.Opens}
    (h : Locus P L W) (stable : Stable P) (ψ : SchemeHomOver v t)
    (N : RigidifiedLineBundle c ε v) (i : Nonempty (N.L ≅ (L.pullbackAlong ψ).L)) :
    AllFibres P N ↔ Set.range ⇑ψ.val ⊆ (W : Set T) := by
  constructor
  · intro a
    exact (rangeCriterion _ _).mpr fun k _ _ s =>
      (h k _).mpr ((stable ψ L N i s).mp (a k s))
  intro a k _ s
  apply (stable ψ L N i s).mpr
  apply (h k _).mp
  rintro _ ⟨z, rfl⟩
  exact a ⟨s z, rfl⟩

theorem Locus.restrict {P : Test c ε} {L : RigidifiedLineBundle c ε t} {W : T.Opens}
    (h : Locus P L W) (stable : Stable P) :
    AllFibres P (L.pullbackAlong (⟨W.ι, rfl⟩ : SchemeHomOver (W.ι ≫ t) t)) := by
  let j : SchemeHomOver (W.ι ≫ t) t := ⟨W.ι, rfl⟩
  exact (h.along stable j (L.pullbackAlong j) ⟨Iso.refl _⟩).mpr (Scheme.Opens.range_ι W).subset

/-- The family classifies bundles satisfying the fibre test. -/
def Classifies (P : Test c ε) (B : RigidifiedLineBundle c ε y) : Prop :=
  ∀ {V : Scheme.{u}} (v : V ⟶ Spec (.of R)) [LocallyOfFiniteType v]
    (N : RigidifiedLineBundle c ε v), FibrewiseAlgEquivZero N → AllFibres P N →
    ∃! ψ : SchemeHomOver v y, Nonempty ((B.pullbackAlong ψ).L ≅ N.L)

/-- Restricting a classifier to any open containing every classifying map
preserves existence and uniqueness. -/
private theorem shrink {P : Test c ε} {B : RigidifiedLineBundle c ε y}
    (h : Classifies P B) (W : Y.Opens)
    (lands : ∀ {V : Scheme.{u}} {v : V ⟶ Spec (.of R)} (ψ : SchemeHomOver v y),
      FibrewiseAlgEquivZero (B.pullbackAlong ψ) → AllFibres P (B.pullbackAlong ψ) →
      Set.range ⇑ψ.val ⊆ (W : Set Y))
    (stable : Stable P) :
    Classifies P (B.pullbackAlong (⟨W.ι, rfl⟩ : SchemeHomOver (W.ι ≫ y) y)) := by
  intro V v _ N hN good
  let j : SchemeHomOver (W.ι ≫ y) y := ⟨W.ι, rfl⟩
  obtain ⟨ψ, ⟨i⟩, unique⟩ := h v N hN good
  have inside := lands ψ (hN.congr ⟨i.symm⟩) (fun k _ s => by
    have a := stable (⟨𝟙 V, Category.id_comp _⟩ : SchemeHomOver v v) N
      (B.pullbackAlong ψ) ⟨i ≪≫ N.pullbackAlongIdIso.symm⟩ s
    exact a.mpr (good k _))
  let q := IsOpenImmersion.lift W.ι ψ.val (by rwa [Scheme.Opens.range_ι])
  have fac : q ≫ W.ι = ψ.val := IsOpenImmersion.lift_fac _ _ _
  let a : SchemeHomOver v (W.ι ≫ y) := ⟨q, by rw [← Category.assoc, fac, ψ.property]⟩
  have eq : postComp j a = ψ := Subtype.ext fac
  refine ⟨a, ⟨B.pullbackAlongPullbackAlongIso j a ≪≫ ?_⟩, ?_⟩
  · rw [eq]
    exact i
  rintro b ⟨ib⟩
  have e := unique (postComp j b) ⟨(B.pullbackAlongPullbackAlongIso j b).symm ≪≫ ib⟩
  exact Subtype.ext ((cancel_mono W.ι).mp (congrArg Subtype.val (e.trans eq.symm)))

private noncomputable def point (L : RigidifiedLineBundle c ε t) (h : FibrewiseAlgEquivZero L) :
    uliftYoneda.{u + 1}.obj T ⟶ (relSubPicPresheaf c ε (algEquivZeroCut c ε)).overTotal :=
  uliftYonedaEquiv.symm ⟨t, ⟨Quotient.mk _ L, h⟩⟩

private theorem evaluate (ψ : SchemeHomOver v t) (L : RigidifiedLineBundle c ε t)
    (h : FibrewiseAlgEquivZero L) :
    uliftYonedaEquiv (uliftYoneda.{u + 1}.map ψ.val ≫ point L h) =
      ⟨v, ⟨Quotient.mk _ (L.pullbackAlong ψ), h.pullback ψ⟩⟩ := by
  let G := relSubPicPresheaf c ε (algEquivZeroCut c ε)
  let a : G.obj (op (Over.mk t)) := ⟨Quotient.mk _ L, h⟩
  let u : Over.mk v ⟶ Over.mk t := Over.homMk ψ.val ψ.property
  have e := Functor.OverTotal.map_ofFibre (G := G) u a
  rw [Functor.OverTotal.ofFibre_mk, Functor.OverTotal.ofFibre_mk] at e
  erw [← uliftYonedaEquiv_naturality (point L h) ψ.val.op, point, Equiv.apply_symm_apply]
  exact e

private theorem comparePoints (B : RigidifiedLineBundle c ε y) (hB : FibrewiseAlgEquivZero B)
    (L : RigidifiedLineBundle c ε t) (hL : FibrewiseAlgEquivZero L)
    (φ : SchemeHomOver v y) (ψ : SchemeHomOver v t) :
    uliftYoneda.{u + 1}.map φ.val ≫ point B hB = uliftYoneda.{u + 1}.map ψ.val ≫ point L hL ↔
    Nonempty ((B.pullbackAlong φ).L ≅ (L.pullbackAlong ψ).L) := by
  rw [← (uliftYonedaEquiv.{u + 1, u, u + 1}).injective.eq_iff,
    evaluate φ B hB, evaluate ψ L hL]
  constructor
  · intro e
    exact Quotient.exact (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj e).2))
  intro i
  apply congrArg (Sigma.mk v)
  exact Subtype.ext (Quotient.sound i)

theorem chart [IsNoetherianRing R] [LocallyOfFiniteType y] [CompactSpace Y]
    (P : Test c ε) (stable : Stable P)
    (opens : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) [LocallyOfFiniteType t]
      (L : RigidifiedLineBundle c ε t), FibrewiseAlgEquivZero L → ∃ W : T.Opens, Locus P L W)
    (B : RigidifiedLineBundle c ε y) (h : Classifies P B)
    (A : Y.Opens) (cut : ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (.of k) ⟶ Y),
      Set.range ⇑s ⊆ (A : Set Y) ↔ IsAlgEquivZero (fibreAt c y s) (fibreModule c y s B.L)) :
    ∃ (X : Scheme.{u}) (f : uliftYoneda.{u + 1}.obj X ⟶
      (relSubPicPresheaf c ε (algEquivZeroCut c ε)).overTotal),
      LocallyOfFiniteType (uliftYonedaEquiv f).1 ∧ CompactSpace X ∧
      (∃ j : X ⟶ Y, IsOpenImmersion j ∧ j ≫ y = (uliftYonedaEquiv f).1) ∧
      ∀ ⦃T : Scheme.{u}⦄ (x : uliftYoneda.{u + 1}.obj T ⟶
        (relSubPicPresheaf c ε (algEquivZeroCut c ε)).overTotal),
        LocallyOfFiniteType (uliftYonedaEquiv x).1 →
        ∃ (W : T.Opens) (φ : (W : Scheme.{u}) ⟶ X),
          (∀ (L : RigidifiedLineBundle c ε (uliftYonedaEquiv x).1),
            Quotient.mk _ L = (uliftYonedaEquiv x).2.val → Locus P L W) ∧
          uliftYoneda.{u + 1}.map φ ≫ f = uliftYoneda.{u + 1}.map W.ι ≫ x ∧
          ∀ ⦃V : Scheme.{u}⦄ (ψ : V ⟶ T) (q : V ⟶ X),
            LocallyOfFiniteType (ψ ≫ (uliftYonedaEquiv x).1) →
            uliftYoneda.{u + 1}.map q ≫ f = uliftYoneda.{u + 1}.map ψ ≫ x →
            ∃ χ : V ⟶ ↑W, χ ≫ W.ι = ψ ∧ χ ≫ φ = q := by
  let a : SchemeHomOver (A.ι ≫ y) y := ⟨A.ι, rfl⟩
  have zero : FibrewiseAlgEquivZero (B.pullbackAlong a) := by
    intro k _ _ s
    apply (fibreZeroTransport B a s).mp
    apply (cut k _).mp
    rintro _ ⟨z, rfl⟩
    exact (s z).property
  have first : Classifies P (B.pullbackAlong a) :=
    shrink h A (fun {_ _} ψ z _ => (rangeCriterion _ _).mpr
    fun k _ _ s => (cut k _).mpr ((fibreZeroTransport B ψ s).mpr (z k s))) stable
  obtain ⟨X, hX⟩ := opens (A.ι ≫ y) _ zero
  let b : SchemeHomOver (X.ι ≫ A.ι ≫ y) (A.ι ≫ y) := ⟨X.ι, rfl⟩
  let D := (B.pullbackAlong a).pullbackAlong b
  have d : FibrewiseAlgEquivZero D := zero.pullback b
  have good : AllFibres P D := hX.restrict stable
  have rep : Classifies P D := shrink first X (fun {_ _} ψ _ g =>
    (hX.along stable ψ ((B.pullbackAlong a).pullbackAlong ψ) ⟨Iso.refl _⟩).mp g) stable
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian y
  have : IsNoetherian Y := {}
  have : CompactSpace (A : Scheme.{u}) :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact (A : Set Y))
  have : IsLocallyNoetherian (A : Scheme.{u}) :=
    LocallyOfFiniteType.isLocallyNoetherian (A.ι ≫ y)
  have : IsNoetherian (A : Scheme.{u}) := {}
  refine ⟨↑X, point D d, ?_, ?_, ⟨X.ι ≫ A.ι, inferInstance, ?_⟩, ?_⟩
  · erw [point, Equiv.apply_symm_apply]
    change LocallyOfFiniteType (X.ι ≫ A.ι ≫ y)
    infer_instance
  · exact isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact (X : Set A))
  · erw [point, Equiv.apply_symm_apply]
    exact Category.assoc _ _ _
  intro T x
  obtain ⟨ξ, rfl⟩ := uliftYonedaEquiv.symm.surjective x
  rw [Equiv.apply_symm_apply]
  change (relSubPicPresheaf c ε (algEquivZeroCut c ε)).OverTotal T at ξ
  obtain ⟨t, ⟨ℓ, hℓ⟩⟩ := ξ
  obtain ⟨L, rfl⟩ := Quotient.exists_rep ℓ
  change FibrewiseAlgEquivZero L at hℓ
  intro ht
  have finiteT : LocallyOfFiniteType t := ht
  obtain ⟨W, hW⟩ := opens t L hℓ
  let w : SchemeHomOver (W.ι ≫ t) t := ⟨W.ι, rfl⟩
  obtain ⟨φ, i, _⟩ := rep (W.ι ≫ t) _ (hℓ.pullback w) (hW.restrict stable)
  have eq := (comparePoints D d L hℓ φ w).mpr i
  refine ⟨W, φ.val, ?_, eq, ?_⟩
  · intro N e k _ s
    obtain ⟨j⟩ : Nonempty (N.L ≅ L.L) := Quotient.exact e
    have r := stable (⟨𝟙 T, Category.id_comp _⟩ : SchemeHomOver t t) L N
      ⟨j ≪≫ L.pullbackAlongIdIso.symm⟩ s
    change P t N s ↔ P t L (s ≫ 𝟙 T) at r
    rw [Category.comp_id] at r
    exact (hW k s).trans r.symm
  intro V ψ q hv he
  change uliftYoneda.{u + 1}.map q ≫ point D d = uliftYoneda.{u + 1}.map ψ ≫ point L hℓ at he
  have baseEq : q ≫ X.ι ≫ A.ι ≫ y = ψ ≫ t := by
    have fst := congrArg uliftYonedaEquiv.{u + 1, u, u + 1} he
    erw [← uliftYonedaEquiv_naturality (point D d) q.op,
      ← uliftYonedaEquiv_naturality (point L hℓ) ψ.op, point, point,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply] at fst
    exact congrArg Sigma.fst fst
  let q' : SchemeHomOver (ψ ≫ t) (X.ι ≫ A.ι ≫ y) := ⟨q, baseEq⟩
  let ψ' : SchemeHomOver (ψ ≫ t) t := ⟨ψ, rfl⟩
  have iq := (comparePoints D d L hℓ q' ψ').mp he
  have g : AllFibres P (L.pullbackAlong ψ') := fun k _ s =>
    (stable q' D (L.pullbackAlong ψ') ⟨iq.some.symm⟩ s).mpr (good k _)
  have lands : Set.range ⇑ψ ⊆ (W : Set T) :=
    (hW.along stable ψ' (L.pullbackAlong ψ') ⟨Iso.refl _⟩).mp g
  let χ := IsOpenImmersion.lift W.ι ψ (by rwa [Scheme.Opens.range_ι])
  have fac : χ ≫ W.ι = ψ := IsOpenImmersion.lift_fac _ _ _
  refine ⟨χ, fac, ?_⟩
  let χ' : SchemeHomOver (ψ ≫ t) (W.ι ≫ t) := ⟨χ, by rw [← Category.assoc, fac]⟩
  have other : uliftYoneda.{u + 1}.map (χ ≫ φ.val) ≫ point D d =
      uliftYoneda.{u + 1}.map ψ ≫ point L hℓ := by
    change uliftYoneda.{u + 1}.map φ.val ≫ point D d =
      uliftYoneda.{u + 1}.map W.ι ≫ point L hℓ at eq
    rw [Functor.map_comp, Category.assoc, eq, ← Category.assoc, ← Functor.map_comp, fac]
  have finiteV : LocallyOfFiniteType (ψ ≫ t) := hv
  have unique := rep (ψ ≫ t) _ (hℓ.pullback ψ') g
  have hi := (comparePoints D d L hℓ (postComp φ χ') ψ').mp other
  exact congrArg Subtype.val (unique.unique hi iq)

/-- First cohomology vanishes on every two-affine cover of the fibre. -/
def Vanishes (c : C ⟶ Spec (.of R)) (t : T ⟶ Spec (.of R)) (M : (pullback c t).Modules)
    {k : Type u} [Field k] (s : Spec (.of k) ⟶ T) : Prop :=
  ∀ W : (pullback (pullback.snd c t) s).TwoAffineOpenCover,
    Subsingleton (W.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H1

theorem transport (ψ : SchemeHomOver v t)
    {M : (pullback c t).Modules} {N : (pullback c v).Modules}
    (i : N ≅ (Scheme.Modules.pullback (baseChangeSnd c ψ)).obj M)
    {k : Type u} [Field k] (s : Spec (.of k) ⟶ V) :
    Vanishes c v N s ↔ Vanishes c t M (s ≫ ψ.val) := by
  refine ⟨descendVanishing ψ i s, ?_⟩
  intro h W
  let p := pullback.fst (pullback.snd c v) s
  have sq := (IsPullback.of_hasPullback (pullback.snd c v) s).paste_horiz
    (isPullback_baseChangeSnd c ψ)
  let j := (Scheme.Modules.pullback p).mapIso i ≪≫
    (Scheme.Modules.pullbackComp p (baseChangeSnd c ψ)).app M
  obtain ⟨A, _, ⟨a⟩⟩ := exists_twoAffineOpenCover_fibre_linearEquiv_sectionsOf_of_isPullback
    c t M (s ≫ ψ.val) (fibreAt c v s) _ sq (fibreModule c v s N) j W
  have := h A
  exact a.toEquiv.subsingleton

theorem classify [IsSeparated c] {g e : ℕ} (U : C.Opens)
    [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    (A : RelEffCartierDiv c g y) (ha : A.SupportedIn U)
    (rep : ∀ ⦃T : Scheme.{u}⦄ (t : T ⟶ Spec (.of R)) (D : RelEffCartierDiv c g t),
      D.SupportedIn U → ∃! φ : SchemeHomOver t y, PullsBackOver A φ.val φ.property D)
    (D : RelEffCartierDiv c (g + e) y) (B : RelEffCartierDiv c e (𝟙 _))
    (eq : D.I = A.I * (B.pullbackAlong y (Category.comp_id _)).I)
    (F : RigidifiedLineBundle c ε y) (L : RigidifiedLineBundle c ε t)
    {I : (pullback c t).IdealSheafData} (hi : I.IsInvertible)
    (hb : (B.pullbackAlong t (Category.comp_id _)).I.IsInvertible)
    (base : ∀ ψ : SchemeHomOver t y,
      Nonempty (Scheme.Modules.rigidify (rigSection c t ε) (pullback.snd c t)
        ((D.pullbackAlong ψ.val ψ.property).lineBundle ⊗ I.module) ≅ (F.pullbackAlong ψ).L))
    (Z : RelEffCartierDiv c g t) (hz : Z.SupportedIn U)
    (N : T.Modules) (hn : Scheme.Modules.IsInvertible N)
    (line : Nonempty (Z.lineBundle ≅
      (L.L ⊗ (I.invModule ⊗ (B.pullbackAlong t (Category.comp_id _)).idealModule)) ⊗
        (Scheme.Modules.pullback (pullback.snd c t)).obj N))
    (only : ∀ (d : ℕ) (Z' : RelEffCartierDiv c d t) (N' : T.Modules),
      Scheme.Modules.IsInvertible N' → Z'.SupportedIn U →
      Nonempty (Z'.lineBundle ≅
        (L.L ⊗ (I.invModule ⊗ (B.pullbackAlong t (Category.comp_id _)).idealModule)) ⊗
          (Scheme.Modules.pullback (pullback.snd c t)).obj N') → Z'.I = Z.I) :
    ∃! ψ : SchemeHomOver t y, Nonempty ((F.pullbackAlong ψ).L ≅ L.L) := by
  obtain ⟨ψ, hzψ, unique⟩ := rep t Z hz
  have split := product B D A eq ψ
  change (A.pullbackAlong ψ.val ψ.property).I = Z.I at hzψ
  rw [hzψ] at split
  refine ⟨ψ, ⟨(base ψ).some.symm ≪≫ (normalize (A := Z)
    (B := B.pullbackAlong t (Category.comp_id _)) L hi
    (Z.isInvertible_I_of_supportedIn U hz) hb _ split hn line.some).some⟩, ?_⟩
  rintro q ⟨i⟩
  apply unique q
  let H := A.pullbackAlong q.val q.property
  have inside : H.SupportedIn U := ha.pullbackAlong _ _
  obtain ⟨M, hm, m⟩ := residual (B := B.pullbackAlong t (Category.comp_id _)) L hi hb H
    (H.isInvertible_I_of_supportedIn U inside) _ (product B D A eq q) ⟨(base q).some ≪≫ i⟩
  exact only g H M hm inside m

end SupportedChart

open SupportedChart

/-- The section twist gives a chart on the locus of vanishing first cohomology. -/
theorem exists_openChart_openImmersion_relSubPicPresheaf_algEquivZeroCut_of_fibrewise_zeroScheme
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of
      R))
    [IsProper c] [Flat c]
    (𝒱 : C.TwoAffineOpenCover)
    (_hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      let _ : Algebra A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤) :=
        Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A),
        ⊤)))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    (hεU : Set.range ε.val ⊆ (U : Set C))
    (g e r : ℕ) (hr : g + e = r)
    (_hg : ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (CommRingCat.of k) ⟶ Spec
      (CommRingCat.of R))
      (𝒲 : (pullback (pullback.snd c (𝟙 (Spec (CommRingCat.of R)))) x).TwoAffineOpenCover),
      Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
        (𝟙_ (pullback (pullback.snd c (𝟙 (Spec (CommRingCat.of R)))) x).Modules)).H1 = g)
    (Y : Scheme.{u}) (y : Y ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType y] [CompactSpace Y]
    (Duniv : RelEffCartierDiv c g y) (hDunivU : Duniv.SupportedIn U)
    (huniv : ∀ ⦃T : Scheme.{u}⦄ (g' : T ⟶ Spec (CommRingCat.of R)) (D : RelEffCartierDiv c g g'),
      D.SupportedIn U →
        ∃! φ : {φ : T ⟶ Y // φ ≫ y = g'}, PullsBackOver Duniv φ.val φ.property D)
    (Dγ : RelEffCartierDiv c e (𝟙 (Spec (CommRingCat.of R))))
    (hDγ : Dγ.SupportedIn U)
    (hχ : ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (CommRingCat.of k) ⟶ Spec
      (CommRingCat.of R))
      (𝒲 : (pullback (pullback.snd c (𝟙 (Spec (CommRingCat.of R)))) x).TwoAffineOpenCover),
      (Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
          (fibreModule c (𝟙 _) x (sectionTwist c ε (𝟙 _) r ⊗ Dγ.idealModule))).H0 : ℤ) -
        Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
          (fibreModule c (𝟙 _) x (sectionTwist c ε (𝟙 _) r ⊗ Dγ.idealModule))).H1 = 1)
    (hsect : ∀ ⦃V : Scheme.{u}⦄ (u : V ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType u] (M :
      (pullback c u).Modules),
      Scheme.Modules.IsInvertible M →
      (∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ V) (𝒲 : (pullback (pullback.snd c u)
        s).TwoAffineOpenCover),
        Subsingleton (𝒲.sectionsOf (fibreAt c u s) (fibreModule c u s M)).H1 ∧
          Module.finrank k (𝒲.sectionsOf (fibreAt c u s) (fibreModule c u s M)).H0 = 1) →
      (∀ (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (CommRingCat.of k) ⟶ V)
        (σ : 𝟙_ (pullback c (x ≫ u)).Modules ⟶ (Scheme.Modules.pullback (mapOnProdOver c x
          rfl)).obj M), σ ≠ 0 →
        ∃ Dx : RelEffCartierDiv c g (x ≫ u), Dx.I = Scheme.Modules.zeroSchemeIdeal σ ∧
          Dx.SupportedIn U) →
      ∃ (D₀ : RelEffCartierDiv c g u) (N : V.Modules), Scheme.Modules.IsInvertible N ∧
        Nonempty (D₀.lineBundle ≅ M ⊗ (Scheme.Modules.pullback (pullback.snd c u)).obj N) ∧
        ∀ (d' : ℕ) (D' : RelEffCartierDiv c d' u) (N' : V.Modules), Scheme.Modules.IsInvertible N'
          → D'.SupportedIn U →
          Nonempty (D'.lineBundle ≅ M ⊗ (Scheme.Modules.pullback (pullback.snd c u)).obj N') → D'.I
            = D₀.I)
    (hZfibγ : ∀ ⦃T : Scheme.{u}⦄ (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
      (L : RigidifiedLineBundle c ε t), FibrewiseAlgEquivZero L →
      ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (CommRingCat.of k) ⟶ T)
        (σ : 𝟙_ (pullback c (x ≫ t)).Modules ⟶ (Scheme.Modules.pullback (mapOnProdOver c x rfl)).obj
          (L.L ⊗ (sectionTwist c ε t r ⊗ (Dγ.pullbackAlong t (Category.comp_id t)).idealModule))),
            σ ≠ 0 →
        ∃ Dx : RelEffCartierDiv c g (x ≫ t), Dx.I = Scheme.Modules.zeroSchemeIdeal σ ∧
          Dx.SupportedIn U)
    (hH0one : ∀ ⦃T : Scheme.{u}⦄ (t : T ⟶ Spec (CommRingCat.of R)) (L : RigidifiedLineBundle c ε
      t), FibrewiseAlgEquivZero L →
      ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T) (𝒲 : (pullback (pullback.snd c t)
        s).TwoAffineOpenCover),
        Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s
          (L.L ⊗ (sectionTwist c ε t r ⊗ (Dγ.pullbackAlong t (Category.comp_id
            t)).idealModule)))).H1 →
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s
          (L.L ⊗ (sectionTwist c ε t r ⊗ (Dγ.pullbackAlong t (Category.comp_id
            t)).idealModule)))).H0 = 1)
    (havoid : ∀ ⦃T : Scheme.{u}⦄ (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
      (L : RigidifiedLineBundle c ε t), FibrewiseAlgEquivZero L →
      ∀ (D₀ : RelEffCartierDiv c g t) (N : T.Modules), Scheme.Modules.IsInvertible N →
        Nonempty (D₀.lineBundle ≅
          (L.L ⊗ (sectionTwist c ε t r ⊗ (Dγ.pullbackAlong t (Category.comp_id t)).idealModule)) ⊗
            (Scheme.Modules.pullback (pullback.snd c t)).obj N) →
        D₀.SupportedIn U)
    (hcut : ∀ ⦃T : Scheme.{u}⦄ (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
      (D : RelEffCartierDiv c r t) (D₀ : RelEffCartierDiv c g t), D₀.SupportedIn U →
      D.I = D₀.I * (Dγ.pullbackAlong t (Category.comp_id t)).I →
      ∃ W : T.Opens, ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ T),
        Set.range ⇑s ⊆ (W : Set T) ↔
          IsAlgEquivZero (fibreAt c t s)
            ((Scheme.Modules.pullback (pullback.fst (pullback.snd c t) s)).obj (D.twistModule c
              ε))) :
    ∃ (X : Scheme.{u}) (f : uliftYoneda.{u + 1}.obj X ⟶ (relSubPicPresheaf c ε (algEquivZeroCut c
      ε)).overTotal),
      LocallyOfFiniteType (uliftYonedaEquiv f).1 ∧ CompactSpace X ∧
      (∃ j : X ⟶ Y, IsOpenImmersion j ∧ j ≫ y = (uliftYonedaEquiv f).1) ∧
      ∀ ⦃T : Scheme.{u}⦄ (x : uliftYoneda.{u + 1}.obj T ⟶ (relSubPicPresheaf c ε (algEquivZeroCut c
        ε)).overTotal),
        LocallyOfFiniteType (uliftYonedaEquiv x).1 →
        ∃ (U' : T.Opens) (φ : (↑U' : Scheme.{u}) ⟶ X),
          (∀ (L : RigidifiedLineBundle c ε (uliftYonedaEquiv x).1), Quotient.mk _ L =
            (uliftYonedaEquiv x).2.val →
            ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T),
              Set.range ⇑s ⊆ (U' : Set T) ↔
                ∀ (𝒲 : (pullback (pullback.snd c (uliftYonedaEquiv x).1) s).TwoAffineOpenCover),
                  Subsingleton (𝒲.sectionsOf (fibreAt c (uliftYonedaEquiv x).1 s) (fibreModule c
                    (uliftYonedaEquiv x).1 s
                    (L.L ⊗ (sectionTwist c ε (uliftYonedaEquiv x).1 r ⊗
                      (Dγ.pullbackAlong (uliftYonedaEquiv x).1 (Category.comp_id
                        _)).idealModule)))).H1) ∧
          uliftYoneda.{u + 1}.map φ ≫ f = uliftYoneda.{u + 1}.map U'.ι ≫ x ∧
          ∀ ⦃T' : Scheme.{u}⦄ (ψ : T' ⟶ T) (φ' : T' ⟶ X),
            LocallyOfFiniteType (ψ ≫ (uliftYonedaEquiv x).1) →
            uliftYoneda.{u + 1}.map φ' ≫ f = uliftYoneda.{u + 1}.map ψ ≫ x →
            ∃ χ : T' ⟶ ↑U', χ ≫ U'.ι = ψ ∧ χ ≫ φ = φ' := by
  subst r
  obtain ⟨DY, eq, inside⟩ := RelEffCartierDiv.exists_supportedIn_I_eq_mul_of_supportedIn U Duniv
    (Dγ.pullbackAlong y (Category.comp_id _)) hDunivU (hDγ.pullbackAlong _ _)
  obtain ⟨A, cut⟩ := hcut y DY Duniv hDunivU eq
  have line := DY.isInvertible_twistModule_and_nonempty_pullback_iso_of_supportedIn c ε U hεU inside
  let F : RigidifiedLineBundle c ε y := ⟨DY.twistModule c ε, line.1, line.2⟩
  let I := fun {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) => (sectionIdeal c ε t) ^ (g + e)
  have hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)), (I t).IsInvertible :=
    fun {_} t => (isInvertible_sectionIdeal_of_range_subset c ε U hεU t).pow _
  let B := fun {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) => Dγ.pullbackAlong t (Category.comp_id t)
  have hb : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)), (B t).I.IsInvertible :=
    fun {_} t => (B t).isInvertible_I_of_supportedIn U (hDγ.pullbackAlong _ _)
  let M := fun {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (L : RigidifiedLineBundle c ε t) =>
    L.L ⊗ ((I t).invModule ⊗ (B t).idealModule)
  have inv : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (L : RigidifiedLineBundle c ε t),
      Scheme.Modules.IsInvertible (M t L) := fun {_} t L =>
    L.isInvertible.tensor ((hi t).isInvertible_invModule.tensor (hb t).isInvertible_module)
  have comparison : ∀ {T V : Scheme.{u}} {t : T ⟶ Spec (.of R)} {v : V ⟶ Spec (.of R)}
      (ψ : SchemeHomOver v t) (L : RigidifiedLineBundle c ε t) (N : RigidifiedLineBundle c ε v),
      Nonempty (N.L ≅ (L.pullbackAlong ψ).L) →
      Nonempty (M v N ≅ (Scheme.Modules.pullback (baseChangeSnd c ψ)).obj (M t L)) := by
    rintro T V t v ψ L N ⟨i⟩
    obtain ⟨j⟩ := nonempty_pullback_sectionTwist_iso_of_range_subset R c ε U hεU ψ (g + e)
    exact ⟨(i ⊗ᵢ Iso.refl _) ≪≫ (SupportedChart.restrict ψ L Dγ (hb t) (hb v) j).some⟩
  let P : Test c ε := fun {_} t L {_} _ s => Vanishes c t (M t L) s
  have stable : Stable P := by
    intro T V t v ψ L N i k _ s
    exact SupportedChart.transport ψ (comparison ψ L N i).some s
  refine SupportedChart.chart P stable ?_ F ?_ A cut
  · intro T t _ L _
    exact exists_opens_range_subset_iff_forall_subsingleton_H1_fibre_of_twoAffineOpenCover
      R c 𝒱 t (M t L) (inv t L)
  intro T t _ L hL all
  obtain ⟨Z, N, hn, iso, unique⟩ := hsect t (M t L) (inv t L)
    (fun k _ s W => ⟨all k s W, hH0one t L hL k s W (all k s W)⟩)
    (hZfibγ t L hL)
  exact SupportedChart.classify U Duniv hDunivU huniv DY Dγ eq F L (hi t) (hb t)
    (fun ψ => RelEffCartierDiv.nonempty_twistModule_pullbackAlong_iso_pullback_of_supportedIn
      c ε U hεU ψ DY inside)
    Z (havoid t L hL Z N hn iso) N hn iso unique

end AlgebraicGeometry.RelPicard
