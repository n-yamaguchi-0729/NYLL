/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.Translation
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.SchemeTheory.Cohomology.Sheaves.CoherentBaseChange
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.TwoTermComplexSectionsEquivBaseChange
public import Nyll.AlgebraicCurves.Cohomology.Cech.BaseChange.CoherentBaseChangeTwoTermComplexH0LinearEquivAnnihilator
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackPreimageBasicOpenIsoUnit

import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback
import StacksFrontier.AlgebraicGeometry.AffineBaseChangeIso.Corner
import Mathlib.RingTheory.LocalProperties.Basic

/-!
# Local equations for relative triviality

The two-term description of sections gives an annihilator when the fibre
dimension is at most one. Necessity can be tested at the maximal ideals of
any test algebra. For sufficiency work on the universal quotient where the
annihilator is the whole ring. A trivial frame there spreads to an open
neighborhood of the chosen point. If either line has no sections at the
point, the same annihilator calculation instead excludes an entire open.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.TwoAffineOpenCover

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_Modules_IsInvertible_exists_ideal_forall_locallyIsoOver_unit_iff_map_eq_bot
namespace P2mSeesawLocalRep

theorem isIso_unit_of_isIso {Y Y' : Scheme.{u}} (e : Y' ≅ Y) :
    IsIso (Scheme.Modules.pullbackPushforwardAdjunction e.hom).unit := by
  have := Stacks.AlgebraicGeometry.AffineBaseChangeIso.isEquivalence_pullback e.hom
  exact (Scheme.Modules.pullbackPushforwardAdjunction e.hom).unit_isIso_of_L_fully_faithful

end P2mSeesawLocalRep
end Scheme_Modules_IsInvertible_exists_ideal_forall_locallyIsoOver_unit_iff_map_eq_bot
end AlgebraicCurves.Geometry.Sheaves.Proofs

open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsInvertible_exists_ideal_forall_locallyIsoOver_unit_iff_map_eq_bot
open P2mSeesawLocalRep
  (isIso_unit_of_isIso)

namespace AlgebraicGeometry.Scheme.Modules.IsInvertible

noncomputable section

section Sections

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}} (p : X ⟶ Spec (.of R))

private theorem scalarAtTop (a : R) :
    (algebraOfHom p ⊤).algebraMap a = p.appTop ((Scheme.ΓSpecIso (.of R)).inv a) := by
  rw [algebraMap_algebraOfHom]
  rw [show p.appLE ⊤ ⊤ le_top = p.appTop from (Scheme.Hom.app_eq_appLE p).symm]

private theorem coordinates {L : X.Modules} (e : L ≅ SheafOfModules.unit X.ringCatSheaf)
    (bij : Function.Bijective p.appTop) :
    let := moduleSectionsOfHom p L ⊤
    Nonempty (Γ(L, ⊤) ≃ₗ[R] R) := by
  intro sectionsL
  let := algebraOfHom p ⊤
  let t : Γ(L, ⊤) →ₗ[R] Γ(X, ⊤) :=
    { toFun := fun s => e.hom.app ⊤ s
      map_add' := fun _ _ => map_add _ _ _
      map_smul' := fun a s => Hom.app_smul e.hom (algebraMap R Γ(X, ⊤) a) s }
  have scalars : Function.Bijective (Algebra.linearMap R Γ(X, ⊤)) := by
    have eq : (Algebra.linearMap R Γ(X, ⊤) : R → Γ(X, ⊤)) =
        p.appTop ∘ (Scheme.ΓSpecIso (.of R)).inv := funext (scalarAtTop p)
    rw [eq]
    exact bij.comp (ConcreteCategory.bijective_of_isIso _)
  have bijL : Function.Bijective t := by
    apply Function.bijective_iff_has_inverse.mpr
    refine ⟨e.inv.app ⊤, fun x => ?_, fun x => ?_⟩
    · exact ConcreteCategory.congr_hom (congrArg (fun f => Hom.app f ⊤) e.hom_inv_id) x
    · exact ConcreteCategory.congr_hom (congrArg (fun f => Hom.app f ⊤) e.inv_hom_id) x
  exact ⟨(LinearEquiv.ofBijective t bijL).trans
    (LinearEquiv.ofBijective _ scalars).symm⟩

private theorem compareSections (q : Y ⟶ Spec (.of R)) (e : X ≅ Y) (over : e.hom ≫ q = p)
    {M : X.Modules} {N : Y.Modules} (a : M ≅ (Modules.pullback e.hom).obj N) :
    let := moduleSectionsOfHom p M ⊤
    let := moduleSectionsOfHom q N ⊤
    Nonempty (Γ(M, ⊤) ≃ₗ[R] Γ(N, ⊤)) := by
  intro sectionsM sectionsN
  let u := (pullbackPushforwardAdjunction e.hom).unit.app N
  have isoUnit := isIso_unit_of_isIso e
  let t : Γ(N, ⊤) →ₗ[R] Γ(M, ⊤) :=
    { toFun := fun s => a.inv.app ⊤ (u.app ⊤ s)
      map_add' := fun x y => by erw [map_add, map_add]
      map_smul' := fun r s => by
        change a.inv.app ⊤ (u.app ⊤ ((algebraOfHom q ⊤).algebraMap r • s)) =
          (algebraOfHom p ⊤).algebraMap r • a.inv.app ⊤ (u.app ⊤ s)
        rw [Hom.app_smul, scalarAtTop, scalarAtTop, ← over, Scheme.Hom.comp_appTop]
        exact Hom.app_smul a.inv _ _ }
  have bij : Function.Bijective t :=
    (ConcreteCategory.bijective_of_isIso (a.inv.app ⊤)).comp
      (ConcreteCategory.bijective_of_isIso (u.app ⊤))
  exact ⟨(LinearEquiv.ofBijective t bij).symm⟩

private theorem annihilatorCriterion (I : Ideal R) :
    Nonempty (I.annihilator ≃ₗ[R] R) ↔ I = ⊥ := by
  constructor
  · rintro ⟨e⟩
    apply bot_unique
    intro x hx
    have zero : x • e.symm 1 = 0 := by
      apply Subtype.ext
      change x * (e.symm 1).val = 0
      rw [mul_comm]
      exact Submodule.mem_annihilator.mp (e.symm 1).property x hx
    have image := congrArg e zero
    rw [LinearEquiv.map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one, map_zero] at image
    exact image
  · rintro rfl
    rw [Submodule.annihilator_bot]
    exact ⟨Submodule.topEquiv⟩

end Sections

section

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (c : X ⟶ Spec (.of A))
  (N : X.Modules)

private abbrev space (B : Type u) [CommRing B] [Algebra A B] := Limits.pullback c (specMap A B)
private abbrev base (B : Type u) [CommRing B] [Algebra A B] := Limits.pullback.snd c (specMap A B)
private abbrev line (B : Type u) [CommRing B] [Algebra A B] :=
  (Modules.pullback (Limits.pullback.fst c (specMap A B))).obj N
private abbrev trivialOn (B : Type u) [CommRing B] [Algebra A B] :=
  Nonempty (line c N B ≅ SheafOfModules.unit (space c B).ringCatSheaf)
private abbrev locally (B : Type u) [CommRing B] [Algebra A B] :=
  LocallyIsoOver (base c B) (line c N B) (SheafOfModules.unit (space c B).ringCatSheaf)

private def detected (h : A) (J : Ideal A) : Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra A B], IsUnit (algebraMap A B h) →
    let := moduleSectionsOfHom (base c B) (line c N B) ⊤
    Nonempty (Γ(line c N B, ⊤) ≃ₗ[B] (J.map (algebraMap A B)).annihilator)

private theorem iteration (B C : Type u) [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
    [Algebra B C] [IsScalarTower A B C] :
    ∃ e : space (base c B) C ≅ space c C,
      e.hom ≫ base c C = base (base c B) C ∧
      Nonempty (line (base c B) (line c N B) C ≅ (Modules.pullback e.hom).obj (line c N C)) := by
  have t := (IsPullback.of_hasPullback (base c B) (specMap B C)).paste_horiz
    (IsPullback.of_hasPullback c (specMap A B))
  have tri : specMap B C ≫ specMap A B = specMap A C := by
    unfold specMap
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  rw [tri] at t
  refine ⟨t.isoPullback, t.isoPullback_hom_snd, ⟨?_⟩⟩
  exact (pullbackComp _ _).app N ≪≫
    pullbackAlongFactorizationIso _ _ _ t.isoPullback_hom_fst N

private theorem throughBasic {B C : Type u} [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] (b : B) (χ : B →ₐ[A] C) (unit : IsUnit (χ b))
    (e : (Modules.pullback (base c B ⁻¹ᵁ PrimeSpectrum.basicOpen b).ι).obj (line c N B) ≅
      SheafOfModules.unit (base c B ⁻¹ᵁ PrimeSpectrum.basicOpen b).toScheme.ringCatSheaf) :
    trivialOn c N C := by
  let d := Spec.map (CommRingCat.ofHom χ.toRingHom)
  let p := Limits.pullback.fst c (specMap A C)
  have comp : d ≫ specMap A B = specMap A C := by
    unfold d specMap
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f : A →+* C => Spec.map (CommRingCat.ofHom f))
      (RingHom.ext χ.commutes)
  let v := Limits.pullback.lift p (base c C ≫ d)
    (show p ≫ c = (base c C ≫ d) ≫ specMap A B by
      rw [Category.assoc, comp]; exact Limits.pullback.condition)
  let V := base c B ⁻¹ᵁ PrimeSpectrum.basicOpen b
  have sub : Set.range v ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change base c B (v x) ∈ PrimeSpectrum.basicOpen b
    rw [← Scheme.Hom.comp_apply, show v ≫ base c B = _ from Limits.pullback.lift_snd _ _ _,
      Scheme.Hom.comp_apply]
    intro mem
    exact (base c C x).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ mem unit)
  let l := IsOpenImmersion.lift V.ι v sub
  have fac : l ≫ V.ι ≫ Limits.pullback.fst c (specMap A B) = p := by
    rw [← Category.assoc, IsOpenImmersion.lift_fac]
    exact Limits.pullback.lift_fst _ _ _
  exact ⟨pullbackAlongFactorizationIso _ l _ fac N ≪≫
    (Modules.pullback l).mapIso (((pullbackComp _ _).app N).symm ≪≫ e) ≪≫ pullbackUnitIso l⟩

private theorem necessity
    (functions : ∀ (B : Type u) [CommRing B] [Algebra A B], Function.Bijective (base c B).appTop)
    {h : A} {J : Ideal A} (test : detected c N h J)
    (B : Type u) [CommRing B] [Algebra A B] (unit : IsUnit (algebraMap A B h))
    (localIso : locally c N B) : J.map (algebraMap A B) = ⊥ := by
  rw [Ideal.map_eq_bot_iff_le_ker]
  intro x hx
  apply eq_zero_of_localization (algebraMap A B x)
  intro m hm
  let C := Localization.AtPrime m
  let χ : B →ₐ[A] C := IsScalarTower.toAlgHom A B C
  obtain ⟨U, mem, ⟨e⟩⟩ := localIso (⟨m, hm.isPrime⟩ : PrimeSpectrum B)
  obtain ⟨_, ⟨b, rfl⟩, hb, inside⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open mem U.isOpen
  have ub : IsUnit (χ b) := IsLocalization.map_units C (⟨b, hb⟩ : m.primeCompl)
  obtain ⟨iso⟩ := throughBasic c N b χ ub
    (LocallyIsoOver.restrict (q := base c B) (fun _ hy => inside hy) e ≪≫ pullbackUnitIso _)
  let := moduleSectionsOfHom (base c C) (line c N C) ⊤
  obtain ⟨equiv⟩ := test C ((χ.commutes h) ▸ unit.map χ)
  obtain ⟨coord⟩ := coordinates (base c C) iso (functions C)
  have killed := (annihilatorCriterion _).mp ⟨equiv.symm.trans coord⟩
  rw [Ideal.map_eq_bot_iff_le_ker] at killed
  exact (χ.commutes x).trans (killed hx)

private theorem universalChart {h : A} {J : Ideal A} (test : detected c N h J)
    (functions : ∀ (B : Type u) [CommRing B] [Algebra A B], Function.Bijective (base c B).appTop)
    [IsProper c] [Flat c] (lineN : IsInvertible N)
    (B : Type u) [CommRing B] [Algebra A B] [IsNoetherianRing B]
    (unit : IsUnit (algebraMap A B h)) (vanish : J.map (algebraMap A B) = ⊥)
    (m : PrimeSpectrum B) (fibre : trivialOn c N m.asIdeal.ResidueField) :
    ∃ g : B, g ∉ m.asIdeal ∧ ∀ (C : Type u) [CommRing C] [Algebra A C] (χ : B →ₐ[A] C),
      IsUnit (χ g) → trivialOn c N C := by
  let f := base c B
  let P := line c N B
  have oneSection (C : Type u) [CommRing C] [Algebra A C] [Algebra B C] [IsScalarTower A B C] :
      let := moduleSectionsOfHom (base c C) (line c N C) ⊤
      Nonempty (Γ(line c N C, ⊤) ≃ₗ[C] C) := by
    let := moduleSectionsOfHom (base c C) (line c N C) ⊤
    have zero : J.map (algebraMap A C) = ⊥ := by
      rw [IsScalarTower.algebraMap_eq A B C, ← Ideal.map_map, vanish, Ideal.map_bot]
    obtain ⟨coord⟩ := test C (by
      rw [IsScalarTower.algebraMap_apply A B C]
      exact unit.map _)
    exact ((annihilatorCriterion _).mpr zero).map coord.trans
  have all (C : Type u) [CommRing C] [Algebra B C] :
      let := moduleSectionsOfHom (base f C) (line f P C) ⊤
      Nonempty (Γ(line f P C, ⊤) ≃ₗ[C] C) := by
    let : Algebra A C := ((algebraMap B C).comp (algebraMap A B)).toAlgebra
    have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let := moduleSectionsOfHom (base f C) (line f P C) ⊤
    let := moduleSectionsOfHom (base c C) (line c N C) ⊤
    obtain ⟨e, comm, ⟨a⟩⟩ := iteration c N B C
    obtain ⟨compare⟩ := compareSections (base f C) (base c C) e comm a
    exact (oneSection C).map compare.trans
  let k := m.asIdeal.ResidueField
  obtain ⟨e, comm, ⟨a⟩⟩ := iteration c N B k
  have bij : Function.Bijective (base f k).appTop := by
    rw [← comm, Scheme.Hom.comp_appTop]
    have : IsIso e.hom := e.isIso_hom
    exact (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).comp (functions k)
  have units (t : Γ(space f k, ⊤)) (ht : t ≠ 0) : IsUnit t := by
    obtain ⟨r, rfl⟩ := bij.surjective t
    obtain ⟨x, rfl⟩ :=
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).surjective r
    have nz : x ≠ 0 := fun zero => ht (by rw [zero, map_zero, map_zero])
    exact ((isUnit_iff_ne_zero.mpr nz).map (Scheme.ΓSpecIso (.of k)).inv.hom).map
      (base f k).appTop.hom
  obtain ⟨g, hg, ⟨frame⟩⟩ :=
    exists_nonempty_pullback_preimage_basicOpen_iso_unit_of_forall_sections_linearEquiv
      f P (lineN.pullback _) (oneSection B) all m units
      ⟨a ≪≫ (Modules.pullback e.hom).mapIso fibre.some ≪≫ pullbackUnitIso _⟩
  exact ⟨g, hg, fun _ _ _ χ hu => throughBasic c N g χ hu frame⟩

private theorem quotientMap (J : Ideal A) (h : A) (B : Type u) [CommRing B] [Algebra A B]
    (vanish : J.map (algebraMap A B) = ⊥) (unit : IsUnit (algebraMap A B h)) :
    Nonempty (Localization.Away (Ideal.Quotient.mk J h) →ₐ[A] B) := by
  rw [Ideal.map_eq_bot_iff_le_ker] at vanish
  let q := Ideal.Quotient.lift J (algebraMap A B) (fun _ hx => vanish hx)
  have hu : IsUnit (q (Ideal.Quotient.mk J h)) := by
    unfold q
    erw [Ideal.Quotient.lift_mk]
    exact unit
  refine ⟨{ IsLocalization.Away.lift _ hu with commutes' := fun a => ?_ }⟩
  change IsLocalization.Away.lift _ hu (algebraMap A _ a) = _
  exact (IsLocalization.Away.lift_eq _ hu (Ideal.Quotient.mk J a)).trans
    (Ideal.Quotient.lift_mk J (algebraMap A B) _)
private def represented (m : PrimeSpectrum A) : Prop :=
  ∃ (h : A) (J : Ideal A), h ∉ m.asIdeal ∧
    ∀ (B : Type u) [CommRing B] [Algebra A B], IsUnit (algebraMap A B h) →
      (locally c N B ↔ J.map (algebraMap A B) = ⊥)

variable [IsNoetherianRing A] [IsProper c] [Flat c]

private theorem localTest (lineN : IsInvertible N) (m : PrimeSpectrum A)
    (small :
      let _ := moduleSectionsOfHom (base c m.asIdeal.ResidueField)
          (line c N m.asIdeal.ResidueField) ⊤
      Module.finrank m.asIdeal.ResidueField Γ(line c N m.asIdeal.ResidueField, ⊤) ≤ 1) :
    ∃ (h : A) (J : Ideal A), h ∉ m.asIdeal ∧ detected c N h J := by
  obtain ⟨G, _, e, _⟩ := exists_twoTermComplex_sectionsEquiv_forall_baseChange c N
    lineN.exists_trivialization
  let k := m.asIdeal.ResidueField
  let := moduleSectionsOfHom (base c k) (line c N k) ⊤
  have dim : G.fibreH0 m ≤ 1 := (e k).finrank_eq.symm.trans_le small
  obtain ⟨h, J, away, ann⟩ := G.exists_nonempty_H0_linearEquiv_annihilator_of_fibreH0_le_one m dim
  refine ⟨h, J, away, fun B _ _ unit => ?_⟩
  let := moduleSectionsOfHom (base c B) (line c N B) ⊤
  exact (ann B unit).map (e B).trans

omit [IsNoetherianRing A] in
private theorem residueUnit {m : PrimeSpectrum A} {a : A} (ha : a ∉ m.asIdeal) :
    IsUnit (algebraMap A m.asIdeal.ResidueField a) := by
  apply isUnit_iff_ne_zero.mpr
  rwa [ne_eq, ← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]

private theorem emptyChart
    (functions : ∀ (B : Type u) [CommRing B] [Algebra A B], Function.Bijective (base c B).appTop)
    (M : X.Modules) (hM : IsInvertible M) (m : PrimeSpectrum A)
    (none : ¬ ∃ s : Γ(line c M m.asIdeal.ResidueField, ⊤), s ≠ 0)
    (implies : ∀ (B : Type u) [CommRing B] [Algebra A B], locally c N B → locally c M B) :
    represented c N m := by
  let k := m.asIdeal.ResidueField
  let := moduleSectionsOfHom (base c k) (line c M k) ⊤
  have trivialSpace : Subsingleton Γ(line c M k, ⊤) :=
    subsingleton_of_forall_eq 0 (fun s => Classical.byContradiction fun ne => none ⟨s, ne⟩)
  obtain ⟨h, J, away, test⟩ := localTest c M hM m
    (by dsimp only; rw [Module.finrank_zero_of_subsingleton]; exact Nat.zero_le _)
  have bad : ¬ J ≤ m.asIdeal := by
    intro contained
    have zero : J.map (algebraMap A k) = ⊥ := by
      rw [Ideal.map_eq_bot_iff_le_ker, Ideal.ker_algebraMap_residueField]
      exact contained
    obtain ⟨e⟩ := test k (residueUnit away)
    obtain ⟨f⟩ := (annihilatorCriterion _).mpr zero
    exact zero_ne_one ((e.trans f).symm.injective (Subsingleton.elim _ _))
  obtain ⟨x, hx, outside⟩ := Set.not_subset.mp bad
  refine ⟨h * x, ⊤, m.isPrime.mul_notMem away outside, fun B _ _ unit => ?_⟩
  rw [Ideal.map_top]
  constructor
  · intro iso
    rw [map_mul, IsUnit.mul_iff] at unit
    have z := necessity c M functions test B unit.1 (implies B iso)
    exact (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hx) unit.2).symm.trans z
  · intro tiny
    have : Subsingleton B := subsingleton_of_zero_eq_one (Ideal.mem_bot.mp
      (tiny ▸ (show (1 : B) ∈ (⊤ : Ideal B) from Submodule.mem_top))).symm
    intro point
    exact (IsEmpty.false (show PrimeSpectrum B from point)).elim

private theorem trivialChart
    (functions : ∀ (B : Type u) [CommRing B] [Algebra A B], Function.Bijective (base c B).appTop)
    (lineN : IsInvertible N) (m : PrimeSpectrum A) (fibre : trivialOn c N m.asIdeal.ResidueField) :
    represented c N m := by
  let k := m.asIdeal.ResidueField
  let := moduleSectionsOfHom (base c k) (line c N k) ⊤
  obtain ⟨coord⟩ := coordinates _ fibre.some (functions k)
  obtain ⟨h, J, away, test⟩ := localTest c N lineN m
    (by dsimp only; erw [coord.finrank_eq, Module.finrank_self])
  obtain ⟨e⟩ := test k (residueUnit away)
  have killed := (annihilatorCriterion _).mp ⟨e.symm.trans coord⟩
  let B := Localization.Away (Ideal.Quotient.mk J h)
  obtain ⟨ψ⟩ := quotientMap J h k killed (residueUnit away)
  let n : PrimeSpectrum B := ⟨RingHom.ker ψ.toRingHom, RingHom.ker_isPrime _⟩
  have : n.asIdeal.IsPrime := n.isPrime
  have over : m.asIdeal = n.asIdeal.comap (Algebra.ofId A B).toRingHom := by
    ext a
    change a ∈ m.asIdeal ↔ ψ (algebraMap A B a) = 0
    rw [ψ.commutes, ← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]
  let lift := Ideal.ResidueField.mapₐ m.asIdeal n.asIdeal (Algebra.ofId A B) over
  have lifted : trivialOn c N n.asIdeal.ResidueField :=
    throughBasic c N 1 lift (by rw [map_one]; exact isUnit_one)
      ((Modules.pullback _).mapIso fibre.some ≪≫ pullbackUnitIso _)
  have unit : IsUnit (algebraMap A B h) := by
    rw [IsScalarTower.algebraMap_apply A (A ⧸ J) B, Ideal.Quotient.algebraMap_eq]
    exact IsLocalization.Away.algebraMap_isUnit _
  have zero : J.map (algebraMap A B) = ⊥ := by
    rw [IsScalarTower.algebraMap_eq A (A ⧸ J) B, ← Ideal.map_map, Ideal.Quotient.algebraMap_eq,
      ((Ideal.map_eq_bot_iff_le_ker _).mpr (show J ≤ RingHom.ker (Ideal.Quotient.mk J) by
        rw [Ideal.mk_ker])), Ideal.map_bot]
  obtain ⟨g, hg, spread⟩ := universalChart c N test functions lineN B unit zero n lifted
  obtain ⟨d, y, eq⟩ := IsLocalization.Away.surj (Ideal.Quotient.mk J h) g
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  have num : g * algebraMap A B h ^ d = algebraMap A B b := by
    rw [IsScalarTower.algebraMap_apply A (A ⧸ J) B,
      IsScalarTower.algebraMap_apply A (A ⧸ J) B, Ideal.Quotient.algebraMap_eq]
    exact eq
  have outside : b ∉ m.asIdeal := by
    rw [over, Ideal.mem_comap]
    change algebraMap A B b ∉ n.asIdeal
    rw [← num]
    exact n.isPrime.mul_notMem hg (fun mem => n.isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ mem (unit.pow d)))
  refine ⟨h * b, J, m.isPrime.mul_notMem away outside, fun C _ _ u => ?_⟩
  rw [map_mul, IsUnit.mul_iff] at u
  refine ⟨necessity c N functions test C u.1, fun z => ?_⟩
  obtain ⟨χ⟩ := quotientMap J h C z u.1
  have ug : IsUnit (χ g) := by
    have eq' := congrArg χ num
    rw [map_mul, χ.commutes b] at eq'
    exact isUnit_of_mul_isUnit_left (eq'.symm ▸ u.2)
  exact LocallyIsoOver.of_iso _ (spread C χ ug).some

end

end

theorem exists_ideal_forall_locallyIsoOver_unit_iff_map_eq_bot
    {A : Type u} [CommRing A] [IsNoetherianRing A] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of
      A))
    [IsProper c] [Flat c]
    (hH0 : ∀ (B : Type u) [CommRing B] [Algebra A B],
      Function.Bijective (Limits.pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap A
        B)))).appTop)
    (N Ninv : X.Modules) (hN : Scheme.Modules.IsInvertible N) (hNinv : Scheme.Modules.IsInvertible
      Ninv)
    (hfib : ∀ (K : Type u) [Field K] [Algebra A K],
      (∃ s : Γ((Scheme.Modules.pullback
          (Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap A K))))).obj N, ⊤), s ≠
            0) →
      (∃ t : Γ((Scheme.Modules.pullback
          (Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap A K))))).obj Ninv, ⊤), t
            ≠ 0) →
        Nonempty ((Scheme.Modules.pullback
            (Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap A K))))).obj N ≅
          SheafOfModules.unit (Limits.pullback c (Spec.map (CommRingCat.ofHom (algebraMap A
            K)))).ringCatSheaf))
    (hinv : ∀ (Y : Scheme.{u}) (g : Y ⟶ X),
      Nonempty ((Scheme.Modules.pullback g).obj N ≅ SheafOfModules.unit Y.ringCatSheaf) →
        Nonempty ((Scheme.Modules.pullback g).obj Ninv ≅ SheafOfModules.unit Y.ringCatSheaf))
    (𝔭 : PrimeSpectrum A) :
    ∃ (h : A) (J : Ideal A), h ∉ 𝔭.asIdeal ∧
      ∀ (B : Type u) [CommRing B] [Algebra A B], IsUnit (algebraMap A B h) →
        (Scheme.Modules.LocallyIsoOver (Limits.pullback.snd c (Spec.map (CommRingCat.ofHom
          (algebraMap A B))))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap A B))))).obj N)
            (SheafOfModules.unit
              (Limits.pullback c (Spec.map (CommRingCat.ofHom (algebraMap A B)))).ringCatSheaf) ↔
          Ideal.map (algebraMap A B) J = ⊥) := by
  let k := 𝔭.asIdeal.ResidueField
  by_cases first : ∃ s : Γ(line c N k, ⊤), s ≠ 0
  · by_cases second : ∃ s : Γ(line c Ninv k, ⊤), s ≠ 0
    · exact trivialChart c N hH0 hN 𝔭 (hfib k first second)
    · apply emptyChart c N hH0 Ninv hNinv 𝔭 second
      intro B _ _ localN x
      obtain ⟨U, hx, ⟨e⟩⟩ := localN x
      let i := (base c B ⁻¹ᵁ U).ι
      let p := Limits.pullback.fst c (specMap A B)
      obtain ⟨iso⟩ := hinv _ (i ≫ p)
        ⟨((pullbackComp i p).app N).symm ≪≫ e ≪≫ pullbackUnitIso i⟩
      exact ⟨U, hx, ⟨(pullbackComp i p).app Ninv ≪≫ iso ≪≫ (pullbackUnitIso i).symm⟩⟩
  · exact emptyChart c N hH0 N hN 𝔭 first (fun _ _ _ => id)

end AlgebraicGeometry.Scheme.Modules.IsInvertible
