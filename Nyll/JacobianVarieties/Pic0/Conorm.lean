/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Maps.PullbackLiesOverLiesOver
public import Nyll.AlgebraicCurves.Divisors.Norm.PushforwardAlongLiesOver
public import Nyll.AlgebraicCurves.Divisors.Semilinear.RestrictSmul

/-! # Conorm as a relation on degree-zero representatives

A pair of divisors agrees above every original place and has no new
support. An operation preserving this relation intertwines the two
actions on the Picard groups.
-/

@[expose] public section

namespace AlgebraicCurve.Pic0

open scoped Pointwise

variable {K F E L : Type*} [Field K] [Field F] [Field E] [Field L]
    [Algebra K F] [Algebra E L] [Algebra F L]

namespace Conorm

/-- The coefficients agree at all places above base places. -/
abbrev Above (D : Divisor K F) (B : Divisor E L) : Prop :=
  ∀ (w : Place E L) (v : Place K F),
    w.toValuationSubring.comap (algebraMap F L) = v.toValuationSubring → B w = D v

/-- The divisor vanishes at places without a restriction to the base. -/
abbrev NoNewSupport (K : Type*) (F : Type*) [Field K] [Field F] [Algebra K F] [Algebra F L]
    (B : Divisor E L) : Prop :=
  ∀ w : Place E L,
    (∀ v : Place K F, w.toValuationSubring.comap (algebraMap F L) ≠ v.toValuationSubring) → B w = 0

/-- The extended divisor has exactly the prescribed coefficients. -/
abbrev Related (D : Divisor K F) (B : Divisor E L) : Prop := Above D B ∧ NoNewSupport K F B

/-- The map sends each degree-zero class to the class of its extended divisor. -/
abbrev Represents (ι : Pic0 K F →+ Pic0 E L) : Prop :=
  ∀ (D : Divisor.degZero (K := K) (F := F)) (B : Divisor.degZero (K := E) (F := L)),
    Above D.val B.val → NoNewSupport K F B.val → ι (mk D) = mk B

variable (K F E L) in
/-- Every degree-zero divisor admits a degree-zero extension. -/
abbrev Total : Prop :=
  ∀ D : Divisor.degZero (K := K) (F := F),
    ∃ B : Divisor.degZero (K := E) (F := L), Related D.val B.val

theorem naturality {ι : Pic0 K F →+ Pic0 E L} (pins : Represents ι) (total : Total K F E L)
    (p : Pic0 K F → Pic0 K F) (q : Pic0 E L → Pic0 E L)
    (a : Divisor.degZero (K := K) (F := F) → Divisor.degZero (K := K) (F := F))
    (b : Divisor.degZero (K := E) (F := L) → Divisor.degZero (K := E) (F := L))
    (ha : ∀ D, p (mk D) = mk (a D)) (hb : ∀ B, q (mk B) = mk (b B))
    (square : ∀ (D : Divisor.degZero (K := K) (F := F)) (B : Divisor.degZero (K := E) (F := L)),
      Related D.val B.val → Related (a D).val (b B).val) :
    Function.Semiconj ι p q := by
  intro x
  obtain ⟨D, rfl⟩ := mk_surjective x
  obtain ⟨B, rel⟩ := total D
  have image := square D B rel
  rw [ha, pins D B rel.1 rel.2, hb]
  exact pins _ _ image.1 image.2

theorem smul {D : Divisor K F} {B : Divisor E L} (rel : Related D B)
    (g : SemilinearAut K F) (h : SemilinearAut E L)
    (comm : ∀ x : F, h • algebraMap F L x = algebraMap F L (g • x)) :
    Related (g • D) (h • B) := by
  have over (w : Place E L) (v : Place K F) :
      (h • w).toValuationSubring.comap (algebraMap F L) = (g • v).toValuationSubring ↔
        w.toValuationSubring.comap (algebraMap F L) = v.toValuationSubring := by
    rw [SemilinearAut.comap_square (g := g) (h := h)
      (i := algebraMap F L) (j := algebraMap F L) comm, SemilinearAut.smul_toValuationSubring]
    exact (MulAction.injective g).eq_iff
  constructor
  · intro W V
    obtain ⟨w, rfl⟩ := MulAction.surjective h W
    obtain ⟨v, rfl⟩ := MulAction.surjective g V
    rw [over, SemilinearAut.divisor_smul_apply_smul, SemilinearAut.divisor_smul_apply_smul]
    exact rel.1 w v
  · intro W empty
    obtain ⟨w, rfl⟩ := MulAction.surjective h W
    rw [SemilinearAut.divisor_smul_apply_smul]
    exact rel.2 w fun v hv => empty (g • v) ((over w v).mpr hv)

end Conorm

theorem conorm_smul_eq_smul_conorm_of_semilinearAut_compatible
    {K F K' F' : Type*} [Field K] [Field F] [Field K'] [Field F']
    [Algebra K F] [Algebra K' F'] [Algebra F F']
    (ι : Pic0 K F →+ Pic0 K' F') (hpin : Conorm.Represents ι) (hex : Conorm.Total K F K' F')
    (σ : SemilinearAut K F) (σ' : SemilinearAut K' F')
    (hcompat : ∀ f : F, σ' • algebraMap F F' f = algebraMap F F' (σ • f)) :
    ∀ x : Pic0 K F, ι (σ • x) = σ' • ι x :=
  Conorm.naturality hpin hex (σ • ·) (σ' • ·)
    (SemilinearAut.degZeroSMulHom σ) (SemilinearAut.degZeroSMulHom σ')
    (SemilinearAut.pic0_smul_mk σ) (SemilinearAut.pic0_smul_mk σ')
    fun _ _ rel => Conorm.smul rel σ σ' hcompat

theorem conorm_correspondence_eq_correspondence_conorm
    (K F F' E FE F'E : Type*) [Field K] [Field F] [Field F'] [Field E] [Field FE] [Field F'E]
    [Algebra K F] [Algebra K F'] [Algebra K E] [Algebra E FE] [Algebra F FE]
    [Algebra K FE] [IsScalarTower K E FE] [IsScalarTower K F FE]
    [Algebra E F'E] [Algebra F' F'E] [Algebra K F'E]
    [IsScalarTower K E F'E] [IsScalarTower K F' F'E]
    [IsAlgClosed K] [CharZero K] [IsAlgClosed E]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional ↥(IntermediateField.adjoin K ({x} : Set F)) F)
    (hfg' : ∃ x : F', Transcendental K x ∧
      FiniteDimensional ↥(IntermediateField.adjoin K ({x} : Set F')) F')
    (hfgE : ∃ x : FE, Transcendental E x ∧
      FiniteDimensional ↥(IntermediateField.adjoin E ({x} : Set FE)) FE)
    (hfgE' : ∃ x : F'E, Transcendental E x ∧
      FiniteDimensional ↥(IntermediateField.adjoin E ({x} : Set F'E)) F'E)
    [IsCurveOver K F] [IsCurveOver K F']
    [IsCurveOver E FE] [IsCurveOver E F'E]
    (hgen : IntermediateField.adjoin E (Set.range (algebraMap F FE)) = ⊤)
    (hgen' : IntermediateField.adjoin E (Set.range (algebraMap F' F'E)) = ⊤)
    (φ ψ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (φE ψE : FE →ₐ[E] F'E) (hφE : φE.toRingHom.IsIntegral) (hψE : ψE.toRingHom.IsIntegral)
    (hcommφ : ∀ f : F, φE (algebraMap F FE f) = algebraMap F' F'E (φ f))
    (hcommψ : ∀ f : F, ψE (algebraMap F FE f) = algebraMap F' F'E (ψ f))
    (hFI : FundamentalIdentityAlong K φ hφ) (hfin : FiniteAlong K ψ)
    (hN : NormFormulaAlong K ψ hfin)
    (hFIE : FundamentalIdentityAlong E φE hφE)
    (hfinE : FiniteAlong E ψE)
    (hNE : NormFormulaAlong E ψE hfinE)
    (ι : Pic0 K F →+ Pic0 E FE)
    (hpin : Conorm.Represents ι) (hex : Conorm.Total K F E FE) :
    ∀ x : Pic0 K F, ι (correspondence φ ψ hφ hψ hFI hfin hN x) =
      correspondence φE ψE hφE hψE hFIE hfinE hNE (ι x) := by
  refine Conorm.naturality hpin hex (correspondence φ ψ hφ hψ hFI hfin hN)
    (correspondence φE ψE hφE hψE hFIE hfinE hNE)
    (degZeroCorrespondence φ ψ hφ hψ hFI) (degZeroCorrespondence φE ψE hφE hψE hFIE)
    (fun _ => rfl) (fun _ => rfl) ?_
  intro D B rel
  have pull := Divisor.pullbackAlong_liesOver_of_liesOver
    K F F' E FE F'E hfg hfg' hfgE hfgE' hgen hgen' φ hφ φE hφE hcommφ D B rel.1 rel.2
  exact Divisor.pushforwardAlong_liesOver_of_liesOver
    K F F' E FE F'E hfg hfg' hfgE hfgE' hgen hgen' ψ hψ ψE hψE hcommψ _ _ pull.1 pull.2

end AlgebraicCurve.Pic0
