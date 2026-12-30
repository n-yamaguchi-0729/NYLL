/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Nyll.SchemeTheory.RingTheory.Differentials.TopForms

/-!
# Orders of top differential forms

Compare integral top-form lattices under base change, express their generators by
basis determinants, and characterize equality of orders by invertibility of the differential map.
-/

@[expose] public section

open AbelianVarieties.NOSProofs.TopFormComposition.BenchOTFMComp
open AbelianVarieties.NOSProofs.TopFormValuation

section

universe u

open scoped TensorProduct

namespace NeronModelInfra.TopFormOrder

/-- Replacing a generator by an integral multiple only increases the order
of the coordinate expressed in the original generator. -/
private lemma coordinate_le (O F : Type u) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field F] [Algebra O F] [IsFractionRing O F]
    {V : Type u} [AddCommGroup V] [Module F V]
    {x y : V} {a b : F} (h : a • x = b • y) (nz : a • x ≠ 0)
    (mem : ∃ r : O, algebraMap O F r • x = y) : addOrd O F b ≤ addOrd O F a := by
  obtain ⟨r, rfl⟩ := mem
  rw [← mul_smul] at h
  have hx : x ≠ 0 := fun e => nz (by rw [e, smul_zero])
  have ha : a ≠ 0 := fun e => nz (by rw [e, zero_smul])
  have eq : a = b * algebraMap O F r := smul_left_injective F hx h
  rw [eq] at ha ⊢
  obtain ⟨hb, hr⟩ := mul_ne_zero_iff.mp ha
  rw [OCA.addOrd_mul O F hb hr]
  exact le_add_of_nonneg_right (OCA.addOrd_algebraMap_nonneg O F r)

theorem integralTopForms_eq_span_and_ord_smul_of_basis
    (R' K' O F : Type u) [CommRing R'] [CommRing K'] [Algebra R' K']
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra R' O]
    [Field F] [Algebra O F] [IsFractionRing O F] [Algebra K' F] [Algebra R' F]
    [IsScalarTower R' O F] [IsScalarTower R' K' F]
    (d : ℕ) (b : Module.Basis (Fin d) O (Ω[O⁄R'])) :
    let _ : Module O (⋀[F]^d (Ω[F⁄K'])) := moduleAlong O F (⋀[F]^d (Ω[F⁄K']))
    integralTopForms R' K' O F d =
        Submodule.span O {topFormMap R' K' O F d (exteriorPower.ιMulti O d b)} ∧
      ∀ a : F, a ≠ 0 → topFormMap R' K' O F d (exteriorPower.ιMulti O d b) ≠ 0 →
        ord R' K' O d F (a • topFormMap R' K' O F d (exteriorPower.ιMulti O d b)) =
          addOrd O F a := by
  classical
  intro moduleO
  let v := topFormMap R' K' O F d (exteriorPower.ιMulti O d b)
  have span : integralTopForms R' K' O F d = Submodule.span O {v} := by
    have h := congrArg (Submodule.map (topFormMap R' K' O F d))
      (Stacks.ExteriorPower.span_ιMulti_eq_top b)
    rw [Submodule.map_span, Set.image_singleton, Submodule.map_top] at h
    exact h.symm
  refine ⟨span, fun a ha hv => ?_⟩
  change latticeOrder O F (integralTopForms R' K' O F d) (a • v) = _
  rw [span]
  unfold latticeOrder
  split
  next h =>
    have eq := h.choose_spec.2.choose_spec
    have nz : a • v ≠ 0 := smul_ne_zero ha hv
    have spans := h.choose_spec.1
    have left : h.choose ∈ Submodule.span O {v} :=
      spans.ge (Submodule.mem_span_singleton_self _)
    have right : v ∈ Submodule.span O {h.choose} :=
      spans.le (Submodule.mem_span_singleton_self _)
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp left
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp right
    exact le_antisymm (coordinate_le O F (x := v) (y := h.choose) (a := a)
      (b := h.choose_spec.2.choose) eq nz ⟨r, hr⟩)
      (coordinate_le O F (x := h.choose) (y := v) (b := a)
        (a := h.choose_spec.2.choose) eq.symm (eq ▸ nz) ⟨s, hs⟩)
  next h => exact (h ⟨v, rfl, a, rfl⟩).elim

theorem exists_det_topFormMap_eq_smul_and_isUnit_iff_bijective_mapBaseChange
    (R' K' O' O F : Type u) [CommRing R'] [CommRing K'] [Algebra R' K']
    [CommRing O'] [Algebra R' O'] [CommRing O] [Algebra R' O] [Algebra O' O] [IsScalarTower R' O' O]
    [CommRing F] [Algebra O F] [Algebra O' F] [IsScalarTower O' O F] [Algebra K' F] [Algebra R' F]
    [IsScalarTower R' O F] [IsScalarTower R' O' F] [IsScalarTower R' K' F]
    (d : ℕ) (b' : Module.Basis (Fin d) O' (Ω[O'⁄R'])) (b : Module.Basis (Fin d) O (Ω[O⁄R'])) :
    ∃ h : O,
      (let _ : Module O' (⋀[F]^d (Ω[F⁄K'])) := moduleAlong O' F (⋀[F]^d (Ω[F⁄K']))
       let _ : Module O (⋀[F]^d (Ω[F⁄K'])) := moduleAlong O F (⋀[F]^d (Ω[F⁄K']))
       topFormMap R' K' O' F d (exteriorPower.ιMulti O' d b') =
         algebraMap O F h • topFormMap R' K' O F d (exteriorPower.ιMulti O d b)) ∧
      (IsUnit h ↔ Function.Bijective (KaehlerDifferential.mapBaseChange R' O' O)) := by
  classical
  let C := Algebra.TensorProduct.basis O b'
  let f := KaehlerDifferential.mapBaseChange R' O' O
  refine ⟨(LinearMap.toMatrix C b f).det, ?_, ?_⟩
  · let mod' := moduleAlong O' F (⋀[F]^d (Ω[F⁄K']))
    let modO := moduleAlong O F (⋀[F]^d (Ω[F⁄K']))
    have nat : topFormMap R' K' O F d (exteriorPower.map d f (exteriorPower.ιMulti O d C)) =
        topFormMap R' K' O' F d (exteriorPower.ιMulti O' d b') := by
      rw [exteriorPower.map_apply_ιMulti, topFormMap_ιMulti, topFormMap_ιMulti]
      refine congrArg (exteriorPower.ιMulti F d) (funext fun i => ?_)
      simp only [Function.comp_apply, C, f, Algebra.TensorProduct.basis_apply,
        KaehlerDifferential.mapBaseChange_tmul, one_smul]
      exact kaehlerMap_kaehlerMap R' R' K' O' O F (b' i)
    rw [← nat, Stacks.ExteriorPower.map_ιMulti_eq_det_smul C b f, map_smul]
    rfl
  · refine ⟨fun h => ?_, fun h => (LinearEquiv.ofBijective f h).isUnit_det C b⟩
    have bij := (LinearEquiv.ofIsUnitDet (f := f) (v := C) (v' := b) h).bijective
    rw [← LinearEquiv.coe_toLinearMap, LinearEquiv.coe_ofIsUnitDet] at bij
    exact bij

private theorem transportedBasis (R S A B : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra S B] [Algebra A B] [Algebra R B]
    [IsScalarTower R A B] [IsScalarTower R S B]
    {d : ℕ} (b : Module.Basis (Fin d) A (Ω[A⁄R]))
    (h : Function.Bijective ((KaehlerDifferential.map R S B B).restrictScalars B ∘ₗ
      KaehlerDifferential.mapBaseChange R A B)) :
    ∃ c : Module.Basis (Fin d) B (Ω[B⁄S]),
      ⇑c = fun i => KaehlerDifferential.map R S A B (b i) := by
  refine ⟨(Algebra.TensorProduct.basis B b).map (LinearEquiv.ofBijective _ h), ?_⟩
  funext i
  simp only [Module.Basis.map_apply, LinearEquiv.ofBijective_apply,
    Algebra.TensorProduct.basis_apply,
    LinearMap.comp_apply, KaehlerDifferential.mapBaseChange_tmul, one_smul,
    LinearMap.restrictScalars_apply]
  exact kaehlerMap_kaehlerMap R R S A B B (b i)

private theorem order_unit_power (A L : Type u) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Field L] [Algebra A L] [IsFractionRing A L]
    {r p : A} (hr : IsUnit r) (hp : IsLocalRing.maximalIdeal A = Ideal.span {p}) (n : ℤ) :
    addOrd A L (algebraMap A L r * algebraMap A L p ^ n) = n := by
  have nz := ((IsDiscreteValuationRing.irreducible_iff_uniformizer p).mpr hp).ne_zero
  have one := addOrd_uniformizer A L p hp
  rw [OCA.addOrd_mul A L (hr.map (algebraMap A L)).ne_zero
      (zpow_ne_zero n ((map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr nz)),
    (OCA.addOrd_algebraMap_eq_zero_iff A L hr.ne_zero).mpr hr, zero_add]
  unfold addOrd at one ⊢
  rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul, ← mul_neg, one, mul_one]

theorem ord_topFormMap_eq_ord_of_map_maximalIdeal_eq
    (R R' K K' O₀ O F₀ F : Type u)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R'] [IsLocalHom (algebraMap
      R R')]
    (hRR' : Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R')
    [Field K] [Algebra R K] [IsFractionRing R K] [Field K'] [Algebra R' K'] [IsFractionRing R' K']
    [Algebra K K'] [Algebra R K'] [IsScalarTower R K K'] [IsScalarTower R R' K']
    [CommRing O₀] [IsDomain O₀] [IsDiscreteValuationRing O₀] [Algebra R O₀] [IsLocalHom (algebraMap
      R O₀)]
    (hO₀ : Ideal.map (algebraMap R O₀) (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal O₀)
    [Field F₀] [Algebra O₀ F₀] [IsFractionRing O₀ F₀] [Algebra K F₀] [Algebra R F₀]
    [IsScalarTower R O₀ F₀] [IsScalarTower R K F₀]
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra R' O] [IsLocalHom (algebraMap R'
      O)]
    (hO : Ideal.map (algebraMap R' O) (IsLocalRing.maximalIdeal R') = IsLocalRing.maximalIdeal O)
    [Field F] [Algebra O F] [IsFractionRing O F] [Algebra K' F] [Algebra R' F]
    [IsScalarTower R' O F] [IsScalarTower R' K' F]
    [Algebra O₀ O] [IsLocalHom (algebraMap O₀ O)] [Algebra R O] [IsScalarTower R O₀ O]
      [IsScalarTower R R' O]
    [Algebra F₀ F] [Algebra O₀ F] [IsScalarTower O₀ O F] [IsScalarTower O₀ F₀ F]
    [Algebra K F] [IsScalarTower K K' F] [IsScalarTower K F₀ F]
    (d : ℕ) (b : Module.Basis (Fin d) O₀ (Ω[O₀⁄R]))
    (hbc : Function.Bijective
      ((KaehlerDifferential.map R R' O O).restrictScalars O ∘ₗ KaehlerDifferential.mapBaseChange R
        O₀ O))
    (a : F₀) (ha : a ≠ 0) :
    let _ : Module O₀ (⋀[F₀]^d (Ω[F₀⁄K])) := moduleAlong O₀ F₀ (⋀[F₀]^d (Ω[F₀⁄K]))
    let _ : Module F₀ (⋀[F]^d (Ω[F⁄K'])) := moduleAlong F₀ F (⋀[F]^d (Ω[F⁄K']))
    ord R' K' O d F (topFormMap K K' F₀ F d (a • topFormMap R K O₀ F₀ d (exteriorPower.ιMulti O₀ d
      b))) =
      ord R K O₀ d F₀ (a • topFormMap R K O₀ F₀ d (exteriorPower.ιMulti O₀ d b)) := by
  intro moduleO₀ moduleF₀
  let _ : Algebra R F := ((algebraMap O F).comp (algebraMap R O)).toAlgebra
  have : IsScalarTower R O F := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R O₀ F := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply R O F, IsScalarTower.algebraMap_apply R O₀ O,
      ← IsScalarTower.algebraMap_apply O₀ O F]
  have : IsScalarTower R K' F := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply R O F, IsScalarTower.algebraMap_apply R R' O,
      ← IsScalarTower.algebraMap_apply R' O F, IsScalarTower.algebraMap_apply R' K' F,
      ← IsScalarTower.algebraMap_apply R R' K']
  obtain ⟨c, hc⟩ := transportedBasis R R' O₀ O b hbc
  have target := (topFormMap_iotaMulti_ne_zero_and_forall_exists_smul_eq R' K' O F d c).1
  have source := (topFormMap_iotaMulti_ne_zero_and_forall_exists_smul_eq R K O₀ F₀ d b).1
  have transport : topFormMap K K' F₀ F d
      (topFormMap R K O₀ F₀ d (exteriorPower.ιMulti O₀ d b)) =
      topFormMap R' K' O F d (exteriorPower.ιMulti O d c) := by
    rw [topFormMap_topFormMap R K K' O₀ F₀ F, ← topFormMap_topFormMap R R' K' O₀ O F,
      topFormMap_ιMulti R R' O₀ O, hc]
  rw [map_smul, transport,
    (integralTopForms_eq_span_and_ord_smul_of_basis R K O₀ F₀ d b).2 _ ha source]
  change ord R' K' O d F (algebraMap F₀ F a • _) = _
  rw [(integralTopForms_eq_span_and_ord_smul_of_basis R' K' O F d c).2 _
    ((map_ne_zero_iff _ (algebraMap F₀ F).injective).mpr ha) target]
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible O₀
  have hp₀ := (IsDiscreteValuationRing.irreducible_iff_uniformizer p).mp hp
  have hp' : IsLocalRing.maximalIdeal O = Ideal.span {algebraMap O₀ O p} := by
    have eq : Ideal.map (algebraMap O₀ O) (IsLocalRing.maximalIdeal O₀) =
        IsLocalRing.maximalIdeal O := by
      rw [← hO₀, ← hO, ← hRR', Ideal.map_map, Ideal.map_map,
        ← IsScalarTower.algebraMap_eq R O₀ O, ← IsScalarTower.algebraMap_eq R R' O]
    rw [← eq, hp₀, Ideal.map_span, Set.image_singleton]
  obtain ⟨n, u, fac⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hp ha
  rw [Units.smul_def, Algebra.smul_def] at fac
  rw [fac, order_unit_power O₀ F₀ u.isUnit hp₀, map_mul, map_zpow₀,
    ← IsScalarTower.algebraMap_apply O₀ F₀ F, ← IsScalarTower.algebraMap_apply O₀ F₀ F,
    IsScalarTower.algebraMap_apply O₀ O F, IsScalarTower.algebraMap_apply O₀ O F,
    order_unit_power O F (u.isUnit.map (algebraMap O₀ O)) hp']

theorem le_ord_and_ord_eq_iff_bijective_mapBaseChange_of_eq_unit_mul_zpow_smul
    (R' K' O' O F : Type u)
    [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Field K'] [Algebra R' K']
      [IsFractionRing R' K']
    (ϖ : R') (hϖ : IsLocalRing.maximalIdeal R' = Ideal.span {ϖ})
    [CommRing O'] [IsDomain O'] [Algebra R' O']
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra R' O] [IsLocalHom (algebraMap R'
      O)]
    (hO : Ideal.map (algebraMap R' O) (IsLocalRing.maximalIdeal R') = IsLocalRing.maximalIdeal O)
    [Algebra O' O] [IsScalarTower R' O' O]
    [Field F] [Algebra O F] [IsFractionRing O F] [Algebra O' F] [IsScalarTower O' O F]
      [IsFractionRing O' F]
    [Algebra K' F] [Algebra R' F] [IsScalarTower R' O F] [IsScalarTower R' O' F] [IsScalarTower R'
      K' F]
    (d : ℕ) (b' : Module.Basis (Fin d) O' (Ω[O'⁄R'])) (b : Module.Basis (Fin d) O (Ω[O⁄R']))
    (m : ℤ) (u : O'ˣ) (σ : ⋀[F]^d (Ω[F⁄K']))
    (hσ : let _ : Module O' (⋀[F]^d (Ω[F⁄K'])) := moduleAlong O' F (⋀[F]^d (Ω[F⁄K']))
      σ = (algebraMap O' F (u : O') * algebraMap O' F (algebraMap R' O' ϖ) ^ m) •
        topFormMap R' K' O' F d (exteriorPower.ιMulti O' d b')) :
    m ≤ ord R' K' O d F σ ∧
    (ord R' K' O d F σ = m ↔ Function.Bijective (KaehlerDifferential.mapBaseChange R' O' O)) := by
  obtain ⟨δ, volume, criterion⟩ :=
    exists_det_topFormMap_eq_smul_and_isUnit_iff_bijective_mapBaseChange R' K' O' O F d b' b
  have source := (topFormMap_iotaMulti_ne_zero_and_forall_exists_smul_eq R' K' O' F d b').1
  have target := (topFormMap_iotaMulti_ne_zero_and_forall_exists_smul_eq R' K' O F d b).1
  let a := algebraMap O' O (u : O')
  have unit : IsUnit a := u.isUnit.map (algebraMap O' O)
  have nonzero : δ ≠ 0 := by
    intro h
    apply source
    rw [volume, h, map_zero, zero_smul]
  have ha := mul_ne_zero unit.ne_zero nonzero
  have hc : algebraMap O F (a * δ) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr ha
  let π := algebraMap R' O ϖ
  have uniform : IsLocalRing.maximalIdeal O = Ideal.span {π} := by
    rw [← hO, hϖ, Ideal.map_span, Set.image_singleton]
  have hp : algebraMap O F π ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer π).mpr uniform).ne_zero
  have power : addOrd O F (algebraMap O F π ^ m) = m := by
    have one := addOrd_uniformizer O F π uniform
    unfold addOrd at one ⊢
    rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul, ← mul_neg, one, mul_one]
  have factor :
      σ = (algebraMap O F π ^ m * algebraMap O F (a * δ)) •
        topFormMap R' K' O F d (exteriorPower.ιMulti O d b) := by
    rw [hσ, volume, smul_smul, map_mul, ← IsScalarTower.algebraMap_apply R' O' F,
      IsScalarTower.algebraMap_apply R' O F, IsScalarTower.algebraMap_apply O' O F (u : O')]
    unfold π a
    rw [mul_comm _ (_ ^ m), mul_assoc]
  rw [factor, (integralTopForms_eq_span_and_ord_smul_of_basis R' K' O F d b).2 _
    (mul_ne_zero (zpow_ne_zero m hp) hc) target, OCA.addOrd_mul O F (zpow_ne_zero m hp) hc, power]
  refine ⟨le_add_of_nonneg_right (OCA.addOrd_algebraMap_nonneg O F _), ?_⟩
  rw [add_eq_left, OCA.addOrd_algebraMap_eq_zero_iff O F ha, IsUnit.mul_iff, ← criterion]
  exact and_iff_right unit

theorem exists_basis_units_int_forall_topFormMap_eq_mul_zpow_smul_of_span_singleton_eq_top
    (R K B B' O : Type u) [CommRing R] [CommRing K] [Algebra R K] (ϖ : R) [IsLocalization.Away ϖ K]
    [CommRing B] [Algebra R B] [CommRing B'] [Algebra B B'] [Algebra K B'] [Algebra R B']
    [IsScalarTower R B B'] [IsScalarTower R K B'] [IsLocalization.Away (algebraMap R B ϖ) B']
    (d : ℕ) (β : Module.Basis (Fin d) B (Ω[B⁄R]))
    (σ : ⋀[B']^d (Ω[B'⁄K])) (hσ : Submodule.span B' {σ} = ⊤)
    [CommRing O] [IsDomain O] [Algebra B O] [Algebra R O] [IsScalarTower R B O]
    (M : Submonoid B) [IsLocalization M O]
    (hϖ0 : algebraMap R O ϖ ≠ 0) (hϖ : (Ideal.span {algebraMap R O ϖ}).IsPrime) :
    ∃ (b' : Module.Basis (Fin d) O (Ω[O⁄R])) (w : Oˣ) (m : ℤ),
      (∀ i, b' i = KaehlerDifferential.map R R B O (β i)) ∧
      ∀ (F : Type u) [Field F] [Algebra O F] [Algebra R F] [Algebra K F] [Algebra B F] [Algebra B'
        F]
        [IsScalarTower R O F] [IsScalarTower R K F] [IsScalarTower B O F] [IsScalarTower R B F]
        [IsScalarTower B B' F] [IsScalarTower K B' F],
        topFormMap K K B' F d σ =
          (algebraMap O F (w : O) * algebraMap O F (algebraMap R O ϖ) ^ m) •
            topFormMap R K O F d (exteriorPower.ιMulti O d b') := by
  have : IsLocalizedModule M (KaehlerDifferential.map R R B O) :=
    KaehlerDifferential.isLocalizedModule_map R B O M
  let c := β.ofIsLocalizedModule O M (KaehlerDifferential.map R R B O)
  have basis : ∀ i, c i = KaehlerDifferential.map R R B O (β i) :=
    β.ofIsLocalizedModule_apply O M (KaehlerDifferential.map R R B O)
  obtain ⟨u, eu⟩ :=
    (span_topFormMap_iotaMulti_eq_top_and_exists_units_eq_smul_of_isLocalization_away
      R K B B' ϖ d β).2 σ hσ
  let p := algebraMap R B ϖ
  obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, frac⟩ := IsLocalization.surj (Submonoid.powers p) (u : B')
  change (u : B') * algebraMap B B' (p ^ k) = algebraMap B B' a at frac
  have ua : IsUnit (algebraMap B B' a) := by
    rw [← frac, map_pow]
    exact u.isUnit.mul ((IsLocalization.Away.algebraMap_isUnit (S := B') p).pow k)
  obtain ⟨m, div⟩ := (IsLocalization.Away.algebraMap_isUnit_iff p).mp ua
  have divides : algebraMap B O a ∣ algebraMap R O ϖ ^ m := by
    rw [IsScalarTower.algebraMap_apply R B O, ← map_pow]
    exact map_dvd (algebraMap B O) div
  obtain ⟨i, -, assoc⟩ := (dvd_prime_pow ((Ideal.span_singleton_prime hϖ0).mp hϖ) m).mp divides
  obtain ⟨w, coef⟩ := assoc.symm
  refine ⟨c, w, (i : ℤ) - k, basis, ?_⟩
  intro F _ _ _ _ _ _ _ _ _ _ _ _
  let t := algebraMap O F (algebraMap R O ϖ)
  have ht : t ≠ 0 := by
    unfold t
    rw [← IsScalarTower.algebraMap_apply R O F, IsScalarTower.algebraMap_apply R K F]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := K) ϖ).map (algebraMap K F)).ne_zero
  have coefficient : algebraMap B' F (u : B') = algebraMap O F (w : O) * t ^ ((i : ℤ) - k) := by
    apply mul_right_cancel₀ (pow_ne_zero k ht)
    rw [mul_assoc, ← zpow_natCast t k, ← zpow_add₀ ht, sub_add_cancel, zpow_natCast, zpow_natCast]
    have relation := congrArg (algebraMap B' F) frac
    rw [map_mul, ← IsScalarTower.algebraMap_apply B B' F, ← IsScalarTower.algebraMap_apply B B' F,
      map_pow, IsScalarTower.algebraMap_apply B O F p, IsScalarTower.algebraMap_apply B O F a,
      ← coef, map_mul, map_pow, mul_comm _ (algebraMap O F (w : O))] at relation
    unfold p at relation
    rw [← IsScalarTower.algebraMap_apply R B O] at relation
    exact relation
  let _ := moduleAlong B' F (⋀[F]^d (Ω[F⁄K]))
  rw [eu, map_smul]
  change algebraMap B' F (u : B') • topFormMap K K B' F d
    (topFormMap R K B B' d (exteriorPower.ιMulti B d β)) = _
  rw [coefficient, topFormMap_topFormMap R K K B B' F,
    ← topFormMap_topFormMap R R K B O F, topFormMap_ιMulti R R B O, ← funext basis]

theorem eq_addOrd_and_bijective_mapBaseChange_of_topFormMap_eq_of_addOrd_le
    (R K R' K' : Type u)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (ϖ : R) (hϖ : IsLocalRing.maximalIdeal R =
      Ideal.span {ϖ})
    [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R'] [IsLocalHom (algebraMap
      R R')]
    (hRR' : Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R')
    [Field K'] [Algebra R' K'] [IsFractionRing R' K'] [Algebra K K'] [Algebra R K']
    [IsScalarTower R K K'] [IsScalarTower R R' K']
    (O₀ F₀ : Type u)
    [CommRing O₀] [IsDomain O₀] [IsDiscreteValuationRing O₀] [Algebra R O₀] [IsLocalHom (algebraMap
      R O₀)]
    (hO₀ : Ideal.map (algebraMap R O₀) (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal O₀)
    [Field F₀] [Algebra O₀ F₀] [IsFractionRing O₀ F₀] [Algebra K F₀] [Algebra R F₀]
    [IsScalarTower R O₀ F₀] [IsScalarTower R K F₀]
    (d : ℕ) (b₀ : Module.Basis (Fin d) O₀ (Ω[O₀⁄R])) (a : F₀) (ha : a ≠ 0)
    (O₁ O' : Type u)
    [CommRing O₁] [Algebra R O₁]
    [CommRing O'] [IsDomain O'] [Algebra R' O'] [Algebra O₁ O'] [Algebra R O']
    [IsScalarTower R O₁ O'] [IsScalarTower R R' O']
    (b₁ : Module.Basis (Fin d) O₁ (Ω[O₁⁄R])) (w₁ : O₁ˣ) (m : ℤ)
    (hbc' : Function.Bijective
      ((KaehlerDifferential.map R R' O' O').restrictScalars O' ∘ₗ KaehlerDifferential.mapBaseChange
        R O₁ O'))
    (O F : Type u)
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra R' O] [IsLocalHom (algebraMap R'
      O)]
    (hO : Ideal.map (algebraMap R' O) (IsLocalRing.maximalIdeal R') = IsLocalRing.maximalIdeal O)
    [Algebra R O] [IsScalarTower R R' O]
    [Algebra O₀ O] [IsLocalHom (algebraMap O₀ O)] [IsScalarTower R O₀ O]
    [Algebra O' O] [IsScalarTower R' O' O] [Algebra O₁ O] [IsScalarTower O₁ O' O] [IsScalarTower R
      O₁ O]
    (hbc : Function.Bijective
      ((KaehlerDifferential.map R R' O O).restrictScalars O ∘ₗ KaehlerDifferential.mapBaseChange R
        O₀ O))
    [Field F] [Algebra O F] [IsFractionRing O F] [Algebra O' F] [IsScalarTower O' O F]
      [IsFractionRing O' F]
    [Algebra K' F] [Algebra R' F] [IsScalarTower R' O F] [IsScalarTower R' O' F] [IsScalarTower R'
      K' F]
    [Algebra K F] [Algebra R F] [IsScalarTower R O F] [IsScalarTower R K F] [IsScalarTower K K' F]
    [Algebra F₀ F] [Algebra O₀ F] [IsScalarTower O₀ O F] [IsScalarTower O₀ F₀ F] [IsScalarTower K F₀
      F]
    [Algebra O₁ F] [IsScalarTower O₁ O F] [IsScalarTower R O₁ F]
    (σ : ⋀[F]^d (Ω[F⁄K]))
    (hT : σ = (algebraMap O₁ F (w₁ : O₁) * algebraMap O₁ F (algebraMap R O₁ ϖ) ^ m) •
        topFormMap R K O₁ F d (exteriorPower.ιMulti O₁ d b₁))
    (hX : topFormMap K K' F F d σ =
        topFormMap K K' F₀ F d (a • topFormMap R K O₀ F₀ d (exteriorPower.ιMulti O₀ d b₀)))
    (hmin : addOrd O₀ F₀ a ≤ m) :
    m = addOrd O₀ F₀ a ∧ Function.Bijective (KaehlerDifferential.mapBaseChange R' O' O) := by
  have : IsScalarTower R K' F := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply R K F, IsScalarTower.algebraMap_apply K K' F,
      ← IsScalarTower.algebraMap_apply R K K']
  have : IsScalarTower O₁ O' F := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply O₁ O F, IsScalarTower.algebraMap_apply O₁ O' O,
      ← IsScalarTower.algebraMap_apply O' O F]
  have : IsScalarTower R O' F := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply R O₁ F, IsScalarTower.algebraMap_apply O₁ O' F,
      ← IsScalarTower.algebraMap_apply R O₁ O']
  have value : ord R' K' O d F (topFormMap K K' F F d σ) = addOrd O₀ F₀ a := by
    rw [hX, ord_topFormMap_eq_ord_of_map_maximalIdeal_eq R R' K K' O₀ O F₀ F
      hRR' hO₀ hO d b₀ hbc a ha]
    exact (integralTopForms_eq_span_and_ord_smul_of_basis R K O₀ F₀ d b₀).2 a ha
      (topFormMap_iotaMulti_ne_zero_and_forall_exists_smul_eq R K O₀ F₀ d b₀).1
  obtain ⟨b, -⟩ := transportedBasis R R' O₀ O b₀ hbc
  obtain ⟨c, hc⟩ := transportedBasis R R' O₁ O' b₁ hbc'
  have parameter : IsLocalRing.maximalIdeal R' = Ideal.span {algebraMap R R' ϖ} := by
    rw [← hRR', hϖ, Ideal.map_span, Set.image_singleton]
  obtain ⟨bound, criterion⟩ :=
    le_ord_and_ord_eq_iff_bijective_mapBaseChange_of_eq_unit_mul_zpow_smul
      R' K' O' O F _ parameter hO d c b m (Units.map (algebraMap O₁ O').toMonoidHom w₁)
      (topFormMap K K' F F d σ) (by
        rw [hT, map_smul, topFormMap_topFormMap R K K' O₁ F F,
          ← topFormMap_topFormMap R R' K' O₁ O' F, topFormMap_ιMulti R R' O₁ O', hc]
        rw [← IsScalarTower.algebraMap_apply R R' O',
          ← IsScalarTower.algebraMap_apply R O' F, ← IsScalarTower.algebraMap_apply R O₁ F,
          IsScalarTower.algebraMap_apply O₁ O' F]
        rfl)
  rw [value] at bound criterion
  exact ⟨le_antisymm bound hmin, criterion.mp (le_antisymm hmin bound)⟩

end NeronModelInfra.TopFormOrder
end
