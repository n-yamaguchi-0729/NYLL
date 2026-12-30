/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.Residue.FiniteResidueFieldFiniteDimensional
public import Nyll.JacobianVarieties.WeilPairing.Divisorial
public import Nyll.JacobianVarieties.WeilPairing.Transform

/-! # The pairing of a correspondence via a common cover

Pull both representatives up to the covering curve. The two projections
then give the same evaluation by transfer. No pairing on its Picard
group is required.
-/

public section

namespace AlgebraicCurve.DivisorialWeilPairingData

private theorem rationalAbove {K F L : Type*} [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra K L] [IsCurveOver K F] [IsAlgClosed K]
    (u : F →ₐ[K] L) (fin : FiniteAlong K u) (w : Place K L) : w.IsRational := by
  let : Algebra F L := algebraAlong u
  have : IsScalarTower K F L := isScalarTower_along u
  have : Module.Finite F L := fin
  have : Module.Finite K (w.restrict F).ResidueField := IsCurveOver.finite_residueField _
  have := w.finite_residueField_of_finiteDimensional (F := F)
  have : Module.Finite K w.ResidueField := Module.Finite.trans (w.restrict F).ResidueField _
  exact w.residueConstants.surjective

private theorem sepAlong {K F L : Type*} [Field K] [Field F] [Field L] [CharZero K]
    [Algebra K F] [Algebra K L] (u : F →ₐ[K] L) (fin : FiniteAlong K u) :
    SeparableAlong K u := by
  let : Algebra F L := algebraAlong u
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Module.Finite F L := fin
  exact inferInstanceAs (Algebra.IsSeparable F L)

theorem pair_correspondence_eq_pair_correspondence
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [CharZero K]
    [IsCurveOver K F]
    {F' : Type*} [Field F'] [Algebra K F'] [HasPrincipalDivisors K F']
    (φ ψ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (hFIφ : FundamentalIdentityAlong K φ hφ) (hfinψ : FiniteAlong K ψ)
    (hNψ : NormFormulaAlong K ψ hfinψ)
    (hFIψ : FundamentalIdentityAlong K ψ hψ) (hfinφ : FiniteAlong K φ)
    (hNφ : NormFormulaAlong K φ hfinφ)
    {n : ℕ} [NeZero n] (e : DivisorialWeilPairingData K F n)
    (x y : Pic0 K F) (hx : (n : ℤ) • x = 0) (hy : (n : ℤ) • y = 0)
    (hcx : (n : ℤ) • Pic0.correspondence φ ψ hφ hψ hFIφ hfinψ hNψ x = 0)
    (hcy : (n : ℤ) • Pic0.correspondence ψ φ hψ hφ hFIψ hfinφ hNφ y = 0) :
    e.pair ⟨Pic0.correspondence φ ψ hφ hψ hFIφ hfinψ hNψ x, Pic0.mem_torsion.mpr hcx⟩
        ⟨y, Pic0.mem_torsion.mpr hy⟩
      = e.pair ⟨x, Pic0.mem_torsion.mpr hx⟩
          ⟨Pic0.correspondence ψ φ hψ hφ hFIψ hfinφ hNφ y, Pic0.mem_torsion.mpr hcy⟩ := by
  classical
  have rat (v : Place K F) : v.IsRational := by
    have := IsCurveOver.finite_residueField v
    exact v.residueConstants.surjective
  have above := rationalAbove φ hfinφ
  let Y : Pic0.torsion K F n := ⟨y, Pic0.mem_torsion.mpr hy⟩
  let X : Pic0.torsion K F n := ⟨x, Pic0.mem_torsion.mpr hx⟩
  obtain ⟨B, hB, rB, -⟩ := e.move Y ∅
  obtain ⟨g, hg, og⟩ := Pic0.torsion.exists_forall_ord_eq_mul Y B hB
  let b : WeilRepresentative K F n := ⟨B, Units.mk0 g hg, og, rB⟩
  let liftedB := b.pull ψ hψ above
  obtain ⟨A, hA, rA, away⟩ := e.move X
    (liftedB.divisor.support.image (Place.restrictAlong φ hφ))
  obtain ⟨f, hf, ofn⟩ := Pic0.torsion.exists_forall_ord_eq_mul X A hA
  let a : WeilRepresentative K F n := ⟨A, Units.mk0 f hf, ofn, rA⟩
  let liftedA := a.pull φ hφ above
  have apart : Disjoint liftedA.divisor.support liftedB.divisor.support :=
    Finset.disjoint_left.mpr fun {w} hw hv =>
      away _ ((a.mem_pull φ hφ above w).mp hw) (Finset.mem_image_of_mem _ hv)
  let top : WeilDatum K F' n := ⟨liftedA, liftedB, apart⟩
  let first := (b.descend ψ hψ hfinψ hNψ rat above liftedA apart.symm).symm
  let second := a.descend φ hφ hfinφ hNφ rat above liftedB apart
  have left : top.symm.pairing = first.symm.pairing :=
    WeilDatum.pairing_eq_pairing_of_pullbackAlong_of_pushforwardAlong_of_separableAlong
      ψ hψ hfinψ (sepAlong ψ hfinψ) rat above top.symm first.symm rfl rfl rfl rfl
  have right : top.pairing = second.pairing :=
    WeilDatum.pairing_eq_pairing_of_pullbackAlong_of_pushforwardAlong_of_separableAlong
      φ hφ hfinφ (sepAlong φ hfinφ) rat above top second rfl rfl rfl rfl
  rw [WeilDatum.symm_pairing, WeilDatum.symm_pairing] at left
  have h₁ : first.classLeft =
      ⟨Pic0.correspondence φ ψ hφ hψ hFIφ hfinψ hNψ x, Pic0.mem_torsion.mpr hcx⟩ := by
    apply Subtype.ext
    exact (congrArg (Pic0.correspondence φ ψ hφ hψ hFIφ hfinψ hNψ) hA)
  have h₂ : second.classRight =
      ⟨Pic0.correspondence ψ φ hψ hφ hFIψ hfinφ hNφ y, Pic0.mem_torsion.mpr hcy⟩ := by
    apply Subtype.ext
    exact (congrArg (Pic0.correspondence ψ φ hψ hφ hFIψ hfinφ hNφ) hB)
  have h₃ : first.classRight = Y := Subtype.ext hB
  have h₄ : second.classLeft = X := Subtype.ext hA
  calc
    _ = e.pair first.classLeft first.classRight := congrArg₂ e.pair h₁.symm h₃.symm
    _ = first.pairing := e.compatible first
    _ = top.pairing := (inv_injective left).symm
    _ = second.pairing := right
    _ = e.pair second.classLeft second.classRight := (e.compatible second).symm
    _ = _ := congrArg₂ e.pair h₄ h₂

end AlgebraicCurve.DivisorialWeilPairingData
