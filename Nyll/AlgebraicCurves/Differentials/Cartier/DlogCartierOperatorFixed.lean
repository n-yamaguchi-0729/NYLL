/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Cartier.CartierFixedness
public import Nyll.AlgebraicCurves.Geometry.NonzeroDifferential
public import Nyll.AlgebraicCurves.Places.Taylor.PDigitsUnique

/-! # Horizontal sections of a Cartier-fixed differential -/

public section

namespace AlgebraicCurve

universe u v

open Cartier CartierLogarithmic KaehlerDifferential

theorem exists_dlog_of_cartierOperator_fixed {K : Type u} {F : Type v}
    [Field K] [Field F] [Algebra K F] [AlgebraicCurve.IsCurveOver K F] (p : ℕ)
    [Fact p.Prime] [CharP K p] [PerfectField K] (x : F)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (C : Ω[F⁄K] →+ Ω[F⁄K])
    (hsemi : ∀ (f : F) (ω : Ω[F⁄K]), C (f ^ p • ω) = f • C ω)
    (hker : ∀ f : F, C (KaehlerDifferential.D K F f) = 0)
    (hlog : ∀ f : F, C (f ^ (p - 1) • KaehlerDifferential.D K F f) = KaehlerDifferential.D K F f)
    (w : Ω[F⁄K]) (hfix : C w = w) :
    ∃ h : F, h ≠ 0 ∧ w = h⁻¹ • KaehlerDifferential.D K F h := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  obtain ⟨t, ht⟩ := exists_D_ne_zero (K := K) (F := F)
  let e := differentialFrame t ht (span_singleton_D_eq_top_of_isCurveOver ht)
  refine (fixed_iff_horizontal (ℓ := p) (t := t) e (by exact one_smul F (D K F t)) C ?_ w).mp hfix
  intro g
  obtain ⟨a, ha, -⟩ := pDigits_existsUnique p x (t := t) ht g
  refine ⟨a, ha, ?_⟩
  rw [ha]
  exact cartier_apply_pDigits p C hsemi hker hlog t a

end AlgebraicCurve
