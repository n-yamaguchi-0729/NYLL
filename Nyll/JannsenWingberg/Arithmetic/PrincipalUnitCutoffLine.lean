/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PrimitiveKummerCharacter
public import Nyll.JannsenWingberg.Arithmetic.PrincipalUnitMidpointRanks
public import Nyll.JannsenWingberg.FiniteAlgebra.CutoffOrthogonalLine
import Nyll.JannsenWingberg.Arithmetic.PrincipalUnitCup
import Nyll.JannsenWingberg.Arithmetic.PadicRamificationIndex

/-! # The cutoff line in the actual principal-unit power-class flag -/

public section

open ClassFieldTheory ClassFieldTheory.Brauer ClassFieldTower.Cohomology ClassFieldTower.ProP
open KummerTheory LocalFieldTheory DiscreteValuationField.LocalField
open scoped ValuativeRel

namespace JannsenWingberg.Arithmetic

attribute [local instance] continuousH1ZModModule separableAbsoluteGalois_locallyCompact

universe u

private theorem map_eq_span_of_cutoff {R W H : Type*} [Field R]
    [AddCommGroup W] [Module R W] [AddCommGroup H] [Module R H] [FiniteDimensional R H]
    (e : W ≃ₗ[R] H) (b : H ≃ₗ[R] Module.Dual R H) (ha : b.toLinearMap.IsAlt)
    (ν : H) (hν : ν ≠ 0) (P C : Submodule R W)
    (hP : P.map e.toLinearMap = (b.toLinearMap.flip ν).ker)
    (hAnn : ∀ (x : C) (y : P), b (e x) (e y) = 0) {d : ℕ}
    (hH : Module.finrank R H = d + 2)
    (hQ : Module.finrank R (P ⧸ C.comap P.subtype) = d) :
    C.map e.toLinearMap = R ∙ ν := by
  let : FiniteDimensional R W := LinearEquiv.finiteDimensional e.symm
  let bW := e.trans (b.trans (LinearEquiv.arrowCongr e.symm (LinearEquiv.refl R R)))
  let w := e.symm ν
  have hw : w ≠ 0 := fun h => hν (e.symm.injective (h.trans e.symm.map_zero.symm))
  have hAlt : bW.toLinearMap.IsAlt := fun x => ha (e x)
  have hKer : P = (bW.toLinearMap.flip w).ker := by
    ext x
    have hm : x ∈ P ↔ e x ∈ P.map e.toLinearMap :=
      ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, heq⟩ => e.injective heq ▸ hy⟩
    rw [hP] at hm
    change x ∈ P ↔ b (e x) (e (e.symm ν)) = 0
    rw [e.apply_symm_apply]
    exact hm
  have h := LinearMap.BilinForm.eq_span_singleton_of_cutoff bW hAlt w hw P C hKer hAnn
    (e.finrank_eq.trans hH) hQ
  rw [h, Submodule.map_span, Set.image_singleton]
  exact congrArg (fun x : H => R ∙ x) (e.apply_symm_apply ν)

section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (q : ℕ+) [Fact (q : ℕ).Prime]
  [Algebra ℚ_[(q : ℕ)] F] [FiniteDimensional ℚ_[(q : ℕ)] F]
  [Algebra.IsSeparable ℚ_[(q : ℕ)] F]
  [Valuation.HasExtension (ValuativeRel.valuation ℚ_[(q : ℕ)]) (ValuativeRel.valuation F)]
  [IsIntegralClosure 𝒪[F] 𝒪[ℚ_[(q : ℕ)]] F]

local notation "R" => ZMod (q : ℕ)
local notation "Γ" => Gal(SeparableClosure F/F)

/-- In the actual principal-unit flag of a finite p-adic extension, the cutoff image is
the marked unramified line once the first units match its cup hyperplane. The rank is the
native rank of the principal-unit interval, and orthogonality uses the original local cup. -/
theorem map_padicPrincipalUnitPowerClass_cutoff_eq_span_of_cup
    {k : ℕ} (hq2 : (q : ℕ) ≠ 2) (hk : 0 < k)
    (he : (𝓂[F] : Ideal 𝒪[F]).ramificationIdx 𝒪[ℚ_[(q : ℕ)]] = ((q : ℕ) - 1) * k)
    {ζ : F} (hζ : IsPrimitiveRoot ζ (q : ℕ))
    {H : Type u} [AddCommGroup H] [Module R H] [FiniteDimensional R H]
    (b : H ≃ₗ[R] Module.Dual R H) (ha : b.toLinearMap.IsAlt) (ν : H) (hν : ν ≠ 0)
    (r : H → ContinuousH1ZMod (p := (q : ℕ)) (G := Γ))
    (hCup : ∀ x y, continuousH1CupProductLifted (p := (q : ℕ)) (G := Γ) (r x) (r y) = 0 →
      b x y = 0)
    (hFull : Module.finrank R H = Module.finrank ℚ_[(q : ℕ)] F + 2) :
    letI : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[(q : ℕ)] F).injective
    letI := powerClassZModModule F q
    let U := fun i => (principalUnitPowerClassSubrepresentation ℚ_[(q : ℕ)] F q i).toSubmodule
    ∀ (e : Additive (PowerClassGroup F q) ≃ₗ[R] H),
      (∀ x : Fˣ, primitiveKummerClassOfCharacter F (q : ℕ) hζ
        (r (e (Additive.ofMul (powerClass F q x)))) = separableKummerH1Class F q
          (Nat.cast_ne_zero.mpr (Fact.out : (q : ℕ).Prime).ne_zero) x) →
      (U 1).map e.toLinearMap = (b.toLinearMap.flip ν).ker →
      (U ((q : ℕ) * k)).map e.toLinearMap = R ∙ ν := by
  intro U e hKummer hFirst
  let := powerClassZModModule F q
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[(q : ℕ)] F).injective
  have hq : (q : ℕ).Prime := Fact.out
  have hprime := natCast_mem_maximalIdeal_pow_padicRamificationIdx (q : ℕ) F
  rw [he] at hprime
  obtain ⟨hRank, _⟩ := finrank_padicPrincipalUnitPowerClass_midpoint F q hq2 hk he hprime
  apply map_eq_span_of_cutoff e b ha ν hν (U 1) (U ((q : ℕ) * k)) hFirst _ hFull hRank
  intro x y
  obtain ⟨u, hu, hux⟩ : ∃ u ∈ fieldPrincipalUnits F ((q : ℕ) * k),
      powerClass F q u = x.val.toMul := x.property
  obtain ⟨v, hv, hvy⟩ : ∃ v ∈ fieldPrincipalUnits F 1,
      powerClass F q v = y.val.toMul := y.property
  have hx : x.val = Additive.ofMul (powerClass F q u) := congrArg Additive.ofMul hux.symm
  have hy : y.val = Additive.ofMul (powerClass F q v) := congrArg Additive.ofMul hvy.symm
  apply hCup
  change continuousH1CupProductLifted (p := (q : ℕ)) (G := Γ)
    (r (e x.val)) (r (e y.val)) = 0
  rw [hx, hy]
  have hRes := (residueCharacteristic_localIntegerValuation_padicExtension (q : ℕ) F).symm
  have hCut : ramificationIndexOfWithZeroValuation (localIntegerValuation F) /
      ((q : ℕ) - 1) ≤ k := by
    rw [← ramificationIdx_padic_eq_ramificationIndex (q : ℕ) F, he,
      Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hq.one_lt)]
  exact continuousH1CupProductLifted_eq_zero_of_principalUnits hq2 hζ hRes
    (Nat.le_refl 1) (Nat.mul_pos hq.pos hk)
    ((Nat.add_le_add_right (Nat.mul_le_mul_left (q : ℕ) hCut) 1).trans_eq (Nat.add_comm _ _))
    hv hu _ _ (hKummer u) (hKummer v)

end

end JannsenWingberg.Arithmetic
