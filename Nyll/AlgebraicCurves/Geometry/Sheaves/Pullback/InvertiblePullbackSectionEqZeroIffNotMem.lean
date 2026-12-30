/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertiblePullbackSectionEqZeroIffMemSupport
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealZeroSchemeIdealInvModuleSection
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
public import Nyll.SchemeTheory.RingTheory.Localization.LocalAlgebra
public import Nyll.AlgebraicCurves.Geometry.Schemes.FunctionFields.RationalMapSpecializesKrullDimensionLeOne
import StacksFrontier.RingTheory.NormalCrossingsChart.IdealSpreadOut
import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization

import Nyll.SchemeTheory.Divisors.LocalComplement
import Nyll.SchemeTheory.Affine.StalkLocalization
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! # Cutting out the boundary of an affine open

Pull the support back to each local spectrum. Minimal primes upstairs
are already of height at most one by the dimension formula for the
map from the spectrum of a stalk. Intersecting principal prime ideals
then gives a single equation without selecting prime factorizations.
-/

public section
universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TopologicalSpace Topology
namespace AlgebraicGeometry
namespace AffineBoundary

private theorem intersection {A : Type u} [CommRing A]
    (S : Set (Ideal A)) (finite : S.Finite)
    (data : ∀ p ∈ S, p.IsPrime ∧ Submodule.IsPrincipal p) :
    ∃ a : A, sInf S = Ideal.span {a} := by
  induction S, finite using Set.Finite.induction_on with
  | empty => exact ⟨1, sInf_empty.trans Ideal.span_singleton_one.symm⟩
  | @insert p S _ _ ih =>
    obtain ⟨prime, principal⟩ := data p (Set.mem_insert _ _)
    obtain ⟨a, eq⟩ := ih (fun q hq => data q (Set.mem_insert_of_mem _ hq))
    rw [sInf_insert, eq]
    by_cases mem : a ∈ p
    · exact ⟨a, inf_eq_right.mpr ((Ideal.span_singleton_le_iff_mem p).mpr mem)⟩
    let b := Submodule.IsPrincipal.generator p
    have gen : Ideal.span {b} = p := Ideal.span_singleton_generator p
    refine ⟨a * b, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ?_)⟩
    · rintro x ⟨hx, hx'⟩
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx'
      have hy : y ∈ Ideal.span {b} := gen.ge ((prime.mem_or_mem hx).resolve_left mem)
      exact Ideal.mem_span_singleton.mpr (mul_dvd_mul_left a (Ideal.mem_span_singleton.mp hy))
    · exact ⟨p.mul_mem_left a (gen.le (Ideal.mem_span_singleton_self _)),
        Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)⟩

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

private theorem small_boundary [X.IsSeparated] (U : X.Opens) (aff : IsAffineOpen U)
    (dense : Dense (U : Set X)) (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (x : X) (hx : x ∉ U) :
    ∃ y : X, y ∉ U ∧ y ⤳ x ∧ ringKrullDim (X.presheaf.stalk y) ≤ 1 := by
  have : IsAffine U := aff
  let a : X.PartialMap U := ⟨U, dense, 𝟙 _⟩
  let b := a.toRationalMap.toPartialMap
  have i : U ≤ b.domain := a.le_domain_toRationalMap
  have : IsDominant (X.homOfLE i) := Opens.isDominant_homOfLE dense i
  have retract : X.homOfLE i ≫ b.hom = 𝟙 _ := a.toPartialMap_toRationalMap_restrict
  have e : b.hom ≫ U.ι = b.domain.ι := by
    apply ext_of_isDominant (X.homOfLE i)
    rw [← Category.assoc, retract, Category.id_comp, Scheme.homOfLE_ι]
  have outside : x ∉ a.toRationalMap.domain := by
    intro h
    let z : b.domain.toScheme := ⟨x, h⟩
    have incl : (b.hom ≫ U.ι) z ∈ U := (b.hom z).property
    rw [e] at incl
    exact hx incl
  obtain ⟨y, hy, sp, dim⟩ :=
    Scheme.RationalMap.exists_specializes_ringKrullDim_le_one_of_not_mem_domain normal
      a.toRationalMap x outside
  exact ⟨y, fun m => hy (i m), sp, dim⟩

private theorem equation (I : X.IdealSheafData) (x : X)
    [UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (small : ∀ z ∈ I.support, ∃ y ∈ I.support, y ⤳ z ∧ ringKrullDim (X.presheaf.stalk y) ≤ 1)
    (rad : (I.stalkIdeal x).IsRadical) :
    ∃ a, I.stalkIdeal x = Ideal.span {a} := by
  let J := I.stalkIdeal x
  have ht (P : Ideal (X.presheaf.stalk x)) (hP : P ∈ J.minimalPrimes) : P.height ≤ 1 := by
    let p : PrimeSpectrum (X.presheaf.stalk x) := ⟨P, hP.isPrime⟩
    let u := X.fromSpecStalk x
    have inside := I.mem_support_fromSpecStalk_iff_stalkIdeal_le x
    obtain ⟨y, hy, sp, dim⟩ := small (u p) ((inside p).mpr hP.le)
    have inRange : y ∈ Set.range u := by
      have hp : u p ∈ Set.range u := ⟨p, rfl⟩
      unfold u at hp ⊢
      rw [Scheme.range_fromSpecStalk] at hp ⊢
      exact sp.trans hp
    obtain ⟨q, rfl⟩ := inRange
    have incl : q.asIdeal ≤ P :=
      (PrimeSpectrum.le_iff_specializes q p).mpr (u.isEmbedding.isInducing.specializes_iff.mp sp)
    have eq : P = q.asIdeal := le_antisymm (hP.2 ⟨q.isPrime, (inside q).mp hy⟩ incl) incl
    rw [eq]
    change ringKrullDim (X.presheaf.stalk (X.fromSpecStalk x q)) ≤ 1 at dim
    erw [X.ringKrullDim_stalk_fromSpecStalk_eq_height] at dim
    exact_mod_cast dim
  rw [← Ideal.radical_eq_iff.mpr rad, ← Ideal.sInf_minimalPrimes]
  apply intersection _ (Ideal.finite_minimalPrimes_of_isNoetherianRing _ J)
  intro P hP
  have : P.IsPrime := hP.isPrime
  refine ⟨this, ?_⟩
  by_cases zero : P = ⊥
  · rw [zero]
    infer_instance
  exact UniqueFactorizationMonoid.isPrincipal_of_height_eq_one
    (le_antisymm (ht P hP)
      (Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr zero)))

private theorem cartier (Z : Closeds X) (away : genericPoint X ∉ Z)
    (factor : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    (small : ∀ z ∈ Z, ∃ y ∈ Z, y ⤳ z ∧ ringKrullDim (X.presheaf.stalk y) ≤ 1) :
    (Scheme.IdealSheafData.vanishingIdeal Z).IsInvertible := by
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  have support : (I.support : Set X) = Z := Scheme.IdealSheafData.coe_support_vanishingIdeal _
  intro x
  obtain ⟨U, aff, hx, _⟩ := exists_isAffineOpen_mem_and_subset (X := X) (U := ⊤) (x := x) trivial
  let V : X.affineOpens := ⟨U, aff⟩
  let A : Type u := Γ(X, U)
  let S : Type u := X.presheaf.stalk x
  let p := (aff.primeIdealOf ⟨x, hx⟩).asIdeal
  have : p.IsPrime := (aff.primeIdealOf ⟨x, hx⟩).isPrime
  let : Algebra A S := (X.presheaf.germ U x hx).hom.toAlgebra
  have : IsLocalization.AtPrime S p := aff.isLocalization_stalk ⟨x, hx⟩
  have : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian V
  have := factor x
  have loc : I.stalkIdeal x = (I.ideal V).map (algebraMap A S) := I.stalkIdeal_eq_map_ideal x V hx
  have reduced : (I.ideal V).IsRadical := by
    unfold I
    rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
    exact PrimeSpectrum.isRadical_vanishingIdeal _
  have rad : (I.stalkIdeal x).IsRadical := by
    apply Ideal.radical_eq_iff.mp
    rw [loc, ← IsLocalization.map_radical p.primeCompl S, Ideal.radical_eq_iff.mpr reduced]
  obtain ⟨z, hz⟩ := equation I x (by
    simp only [← SetLike.mem_coe, support]
    exact small) rad
  obtain ⟨⟨a, d⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
  have eq : (I.ideal V).map (algebraMap A S) = (Ideal.span {a}).map (algebraMap A S) := by
    rw [← loc, hz, Ideal.map_span, Set.image_singleton, ← IsLocalization.mk'_spec S a d,
      Ideal.span_singleton_mul_right_unit (IsLocalization.map_units S d)]
  have nz : a ≠ 0 := by
    intro zero
    have point : genericPoint X ∈ Set.range (X.fromSpecStalk x) := by
      rw [Scheme.range_fromSpecStalk]
      exact genericPoint_specializes x
    obtain ⟨q, hq⟩ := point
    apply away
    change genericPoint X ∈ (Z : Set X)
    rw [← hq, ← support]
    apply (I.mem_support_fromSpecStalk_iff_stalkIdeal_le x q).mpr
    rw [loc, eq, zero, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.map_bot]
    exact bot_le
  obtain ⟨f, hf, left, right⟩ := Ideal.exists_notMem_mul_mem_of_map_eq_map (q := p)
    (I := I.ideal V) (J := Ideal.span {a}) (IsNoetherian.noetherian _)
    (Submodule.fg_span_singleton a) S eq
  have mem : x ∈ X.basicOpen f := (aff.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hx⟩ f).mpr hf
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  have := aff.isLocalization_basicOpen f
  let T : Type u := Γ(X, X.basicOpen f)
  have inj : Function.Injective (algebraMap A T) :=
    IsLocalization.injective T (powers_le_nonZeroDivisors_of_noZeroDivisors
      (show f ≠ 0 from fun h => hf (h ▸ p.zero_mem)))
  have : Nonempty (X.basicOpen f) := ⟨⟨x, mem⟩⟩
  refine ⟨V, f, mem, algebraMap A T a, ?_, ?_⟩
  · change algebraMap A T a ∈ nonZeroDivisors T
    exact mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _ inj).mpr nz)
  · rw [← I.map_ideal_basicOpen V f]
    have hunit : IsUnit (algebraMap A T f) := IsLocalization.Away.algebraMap_isUnit f
    simpa only [Ideal.map_span, Set.image_singleton] using!
      Ideal.map_eq_map_of_mul_mem (algebraMap A T) hunit left right

end AffineBoundary

namespace Scheme.Modules

theorem exists_isInvertible_pullbackSection_eq_zero_iff_notMem_of_isAffineOpen
    (k : Type u) [Field k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [IsSeparated t] [IsIntegral X] [Smooth t] (U : X.Opens) (hU : IsAffineOpen U) :
    ∃ (L : X.Modules) (_ : Scheme.Modules.IsInvertible L) (θ : 𝟙_ X.Modules ⟶ L),
      ∀ (K : Type u) [Field K] (z : Spec (CommRingCat.of K) ⟶ X),
        Scheme.Modules.pullbackUnitHom z θ = 0 ↔ z (IsLocalRing.closedPoint K) ∉ U := by
  rcases Set.eq_empty_or_nonempty (U : Set X) with empty | nonempty
  · refine ⟨𝟙_ X.Modules, IsInvertible.unit X, 0, fun K _ z => ⟨fun _ => ?_, fun _ => ?_⟩⟩
    · exact fun h => (Set.nonempty_of_mem (s := (U : Set X)) h).ne_empty empty
    · erw [pullbackUnitHom_def, Functor.map_zero, comp_zero]
      rfl
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian t
  have : X.IsSeparated := ⟨by rw [← terminal.comp_from t]; infer_instance⟩
  have factor (x : X) : UniqueFactorizationMonoid (X.presheaf.stalk x) := by
    have := isRegularLocalRing_stalk_of_smooth_over_field t x
    exact IsRegularLocalRing.uniqueFactorizationMonoid _
  let Z : Closeds X := ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl⟩
  have η : genericPoint X ∈ U := ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr
    (by rw [Set.univ_inter]; exact nonempty)
  have line := AffineBoundary.cartier Z (fun h => h η) factor
    (AffineBoundary.small_boundary U hU (U.isOpen.dense nonempty)
      (fun x => by have := factor x; infer_instance))
  refine ⟨_, line.isInvertible_invModule, (Scheme.IdealSheafData.vanishingIdeal Z).invModuleSection,
    fun K _ z => ?_⟩
  rw [IsInvertible.pullbackSection_eq_zero_iff_mem_support line.isInvertible_invModule,
    line.zeroSchemeIdeal_invModuleSection, ← SetLike.mem_coe,
    Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

end Scheme.Modules
end AlgebraicGeometry
