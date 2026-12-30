/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Cartier.CartierCoordinates
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver

/-! # The action of a Cartier operator in a chosen power basis -/

public section

namespace AlgebraicCurve

open Cartier PthPower

theorem cartier_eq_of_cartierLaws {K F : Type*} [Field K] [Field F]
  [Algebra K F]
    [AlgebraicCurve.IsCurveOver K F] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectField K] [CharP F p]
    (x : F) [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (t : F) (hdt : KaehlerDifferential.D K F t ≠ 0)
    (hspan : Submodule.span F {KaehlerDifferential.D K F t} = ⊤)
    (hsep : ∀ y : F, IsSeparable (adjoinPthPowers (ℓ := p) t).toSubfield y)
    (hdeg : (minpoly (pthPowers F p) t).natDegree = p)
    (C : Ω[F⁄K] →+ Ω[F⁄K])
    (hsemi : ∀ (f : F) (ω : Ω[F⁄K]), C (f ^ p • ω) = f • C ω)
    (hker : ∀ f : F, C (KaehlerDifferential.D K F f) = 0)
    (hlog : ∀ f : F, C (f ^ (p - 1) • KaehlerDifferential.D K F f) = KaehlerDifferential.D K F f)
    (ω : Ω[F⁄K]) :
    cartier (K := K) t hdt hspan hsep hdeg ω = C ω := by
  let u := differentialCoordinate t hdt hspan ω
  let digits (i : Fin p) := pthRoot (powerCoefficients t hsep hdeg u i)
  have expansion : u = ∑ i : Fin p, digits i ^ p * t ^ (i : ℕ) := by
    simp only [digits, pthRoot_pow]
    exact powerCoefficients_spec t hsep hdeg u
  have present : ω = (∑ i : Fin p, digits i ^ p * t ^ (i : ℕ)) • KaehlerDifferential.D K F t := by
    rw [← expansion]
    exact differentialCoordinate_spec t hdt hspan ω
  exact (cartier_apply_pDigits p C hsemi hker hlog t digits).symm.trans
    (congrArg C present.symm)

end AlgebraicCurve
