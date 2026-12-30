/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.CharP.Algebra
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.JacobianVarieties.Pic0.Transport
public import Nyll.JacobianVarieties.Pic0.TorsionOrdEqMul
public import Nyll.JacobianVarieties.WeilPairing.Divisorial
public import Nyll.JacobianVarieties.WeilPairing.Transform

/-! # Adjointness on the Picard groups by descent of a pair of representatives -/

@[expose] public section

namespace AlgebraicCurve.DivisorialWeilPairingData

private theorem rationalPlace {K F : Type*} [Field K] [Field F] [Algebra K F]
    [IsAlgClosed K] [IsCurveOver K F] (v : Place K F) : v.IsRational :=
  (Place.isRational_iff_deg_eq_one v).mpr (IsCurveOver.deg_eq_one_of_isAlgClosed v)

private theorem pair_transfer
    {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    [IsAlgClosed K] [IsCurveOver K F] [IsCurveOver K F']
    (u : F →ₐ[K] F') (hu : u.toRingHom.IsIntegral)
    (hFI : FundamentalIdentityAlong K u hu) (hfin : FiniteAlong K u)
    (hN : NormFormulaAlong K u hfin)
    {n : ℕ} [NeZero n] (e' : DivisorialWeilPairingData K F' n) (e : DivisorialWeilPairingData K F n)
    (x : Pic0 K F) (hx : (n : ℤ) • x = 0)
    (y : Pic0 K F') (hy : (n : ℤ) • y = 0)
    (D₀ : Divisor.degZero (K := K) (F := F)) (hD₀ : Pic0.mk D₀ = x)
    (x' : Pic0 K F') (hx'def : x' = Pic0.mk ⟨Divisor.pullbackAlong u hu (D₀ : Divisor K F),
        Divisor.pullbackAlong_mem_degZero u hu hFI D₀.property⟩) (hx' : (n : ℤ) • x' = 0)
    (hy₀ : (n : ℤ) • Pic0.pushforwardAlongHom u hu hfin hN y = 0)
    (transfer : ∀ (upper : WeilDatum K F' n) (lower : WeilDatum K F n),
      upper.D₁ = Divisor.pullbackAlong u hu lower.D₁ →
      upper.f₁ = u lower.f₁ →
      lower.D₂ = Divisor.pushforwardAlong u hu upper.D₂ →
      lower.f₂ = (let _ : Algebra F F' := algebraAlong u; Algebra.norm F upper.f₂) →
      upper.pairing = lower.pairing) :
    e'.pair ⟨x', Pic0.mem_torsion.mpr hx'⟩ ⟨y, Pic0.mem_torsion.mpr hy⟩
      = e.pair ⟨x, Pic0.mem_torsion.mpr hx⟩
        ⟨Pic0.pushforwardAlongHom u hu hfin hN y, Pic0.mem_torsion.mpr hy₀⟩ := by
  classical
  let X : Pic0.torsion K F n := ⟨x, Pic0.mem_torsion.mpr hx⟩
  let Y : Pic0.torsion K F' n := ⟨y, Pic0.mem_torsion.mpr hy⟩
  obtain ⟨d, -, hd⟩ := e'.exists_datum Y Y
  obtain ⟨D, hD, split, avoid⟩ :=
    e.move X (d.D₂.support.image (Place.restrictAlong u hu))
  obtain ⟨f, hf, ord⟩ := Pic0.torsion.exists_forall_ord_eq_mul X D hD
  let a : WeilRepresentative K F n := ⟨D, Units.mk0 f hf, ord, split⟩
  have apart : Disjoint (a.pull u hu rationalPlace).divisor.support d.D₂.support :=
    Finset.disjoint_left.mpr fun {w} hw hv =>
      avoid _ ((a.mem_pull u hu rationalPlace w).mp hw) (Finset.mem_image_of_mem _ hv)
  let up : WeilDatum K F' n := ⟨a.pull u hu rationalPlace, d.right, apart⟩
  let down := a.descend u hu hfin hN rationalPlace rationalPlace d.right apart
  have hu₁ : up.classLeft = ⟨x', Pic0.mem_torsion.mpr hx'⟩ :=
    Subtype.ext ((congrArg (Pic0.pullbackAlongHom u hu hFI)
      (hD.trans hD₀.symm)).trans hx'def.symm)
  have hu₂ : up.classRight = Y := hd
  have hd₁ : down.classLeft = X := Subtype.ext hD
  have hd₂ : down.classRight =
      ⟨Pic0.pushforwardAlongHom u hu hfin hN y, Pic0.mem_torsion.mpr hy₀⟩ :=
    Subtype.ext (congrArg (Pic0.pushforwardAlongHom u hu hfin hN)
      (congrArg Subtype.val hd))
  calc
    _ = e'.pair up.classLeft up.classRight := congrArg₂ e'.pair hu₁.symm hu₂.symm
    _ = up.pairing := e'.compatible up
    _ = down.pairing := transfer up down rfl rfl rfl rfl
    _ = e.pair down.classLeft down.classRight := (e.compatible down).symm
    _ = _ := congrArg₂ e.pair hd₁ hd₂

/-- The pairing adjointness formula for an extension in characteristic zero. -/
theorem pair_pullbackAlong_eq_pair_pushforwardAlongHom
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [CharZero K] [IsCurveOver K F]
    {F' : Type*} [Field F'] [Algebra K F'] [IsCurveOver K F']
    (u : F →ₐ[K] F') (hu : u.toRingHom.IsIntegral)
    (hFI : FundamentalIdentityAlong K u hu) (hfin : FiniteAlong K u)
    (hN : NormFormulaAlong K u hfin)
    {n : ℕ} [NeZero n] (e' : DivisorialWeilPairingData K F' n) (e : DivisorialWeilPairingData K F n)
    (x : Pic0 K F) (hx : (n : ℤ) • x = 0)
    (y : Pic0 K F') (hy : (n : ℤ) • y = 0)
    (D₀ : Divisor.degZero (K := K) (F := F)) (hD₀ : Pic0.mk D₀ = x)
    (x' : Pic0 K F') (hx'def : x' = Pic0.mk ⟨Divisor.pullbackAlong u hu (D₀ : Divisor K F),
        Divisor.pullbackAlong_mem_degZero u hu hFI D₀.property⟩) (hx' : (n : ℤ) • x' = 0)
    (hy₀ : (n : ℤ) • Pic0.pushforwardAlongHom u hu hfin hN y = 0) :
    e'.pair ⟨x', Pic0.mem_torsion.mpr hx'⟩ ⟨y, Pic0.mem_torsion.mpr hy⟩
      = e.pair ⟨x, Pic0.mem_torsion.mpr hx⟩
        ⟨Pic0.pushforwardAlongHom u hu hfin hN y, Pic0.mem_torsion.mpr hy₀⟩ := by
  have hsep : SeparableAlong K u := by
    let : Algebra F F' := algebraAlong u
    have : Module.Finite F F' := hfin
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    change Algebra.IsSeparable F F'
    infer_instance
  exact pair_transfer u hu hFI hfin hN e' e x hx y hy D₀ hD₀ x' hx'def hx' hy₀
    (WeilDatum.pairing_eq_pairing_of_pullbackAlong_of_pushforwardAlong_of_separableAlong
      u hu hfin hsep rationalPlace rationalPlace)

/-- The pairing adjointness formula for a purely inseparable extension. -/
theorem pair_pullbackAlong_eq_pair_pushforwardAlongHom_of_isPurelyInseparable
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [IsCurveOver K F]
    {F' : Type*} [Field F'] [Algebra K F'] [IsCurveOver K F']
    (u : F →ₐ[K] F') (hu : u.toRingHom.IsIntegral)
    (hFI : FundamentalIdentityAlong K u hu) (hfin : FiniteAlong K u)
    (hN : NormFormulaAlong K u hfin)
    (hpi : let : Algebra F F' := algebraAlong u; IsPurelyInseparable F F')
    {n : ℕ} [NeZero n] (e' : DivisorialWeilPairingData K F' n) (e : DivisorialWeilPairingData K F n)
    (x : Pic0 K F) (hx : (n : ℤ) • x = 0)
    (y : Pic0 K F') (hy : (n : ℤ) • y = 0)
    (D₀ : Divisor.degZero (K := K) (F := F)) (hD₀ : Pic0.mk D₀ = x)
    (x' : Pic0 K F') (hx'def : x' = Pic0.mk ⟨Divisor.pullbackAlong u hu (D₀ : Divisor K F),
        Divisor.pullbackAlong_mem_degZero u hu hFI D₀.property⟩) (hx' : (n : ℤ) • x' = 0)
    (hy₀ : (n : ℤ) • Pic0.pushforwardAlongHom u hu hfin hN y = 0) :
    e'.pair ⟨x', Pic0.mem_torsion.mpr hx'⟩ ⟨y, Pic0.mem_torsion.mpr hy⟩
      = e.pair ⟨x, Pic0.mem_torsion.mpr hx⟩
        ⟨Pic0.pushforwardAlongHom u hu hfin hN y, Pic0.mem_torsion.mpr hy₀⟩ := by
  exact pair_transfer u hu hFI hfin hN e' e x hx y hy D₀ hD₀ x' hx'def hx' hy₀
    (WeilDatum.pairing_eq_pairing_of_pullbackAlong_of_pushforwardAlong_of_isPurelyInseparable
      u hu hfin hpi hFI rationalPlace rationalPlace)

end AlgebraicCurve.DivisorialWeilPairingData
