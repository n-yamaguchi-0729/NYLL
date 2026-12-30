/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PrimitiveKummerCharacter
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.KummerConjugation
import Nyll.JannsenWingberg.Arithmetic.KummerCupEvaluation
import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.CoprimeEulerCharacters

/-! # Conjugation of the explicit primitive-root Kummer characters -/

public section

namespace JannsenWingberg.Arithmetic

open CategoryTheory ClassFieldTheory.Brauer ClassFieldTower.ProP
open ContinuousCohomology KummerTheory

universe u

variable (L : Type u) [Field L] (p : ℕ) [Fact p.Prime]

local notation "Ω" => SeparableClosure L
local notation "Γ" => Gal(Ω/L)
local notation "H" => ContinuousH1ZMod (p := p) (G := Γ)
local notation "Mu" => separableMuTopRep L p

attribute [local instance] separableAbsoluteGalois_locallyCompact

/-- Under a semilinear field automorphism, the Kummer character of the conjugate
unit is the original character precomposed by inverse Galois conjugation and
multiplied by the automorphism's exponent on the specified root. -/
theorem primitiveKummerCharacter_conjugation (hpL : (p : L) ≠ 0)
    {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (τ : L ≃+* L) (l : Ω ≃+* Ω)
    (hl : ∀ x : L, l (algebraMap L Ω x) = algebraMap L Ω (τ x))
    (u : ZMod p) (hu : τ ζ = ζ ^ u.val)
    (a : Lˣ) (c d : H)
    (hc : primitiveKummerClassOfCharacter L p hζ c =
      separableKummerH1Class L ⟨p, (Fact.out : p.Prime).pos⟩ hpL a)
    (hd : primitiveKummerClassOfCharacter L p hζ d =
      separableKummerH1Class L ⟨p, (Fact.out : p.Prime).pos⟩ hpL
        (Units.map τ.toMonoidHom a))
    (σ : Γ) :
    d (Additive.ofMul σ) = u * c (Additive.ofMul
      (separableKummerConjugationPullback L τ l hl σ)) := by
  have hp : p.Prime := Fact.out
  let : NeZero p := ⟨hp.ne_zero⟩
  let n : ℕ+ := ⟨p, hp.pos⟩
  let z := algebraMap L Ω ζ
  let hRoot : IsPrimitiveRoot z p := hζ.map_of_injective (algebraMap L Ω).injective
  let e := separableMuCoordinates L p hRoot
  have hTriv (g : Γ) (x : Mu) : (Mu).ρ g x = x := by
    obtain ⟨r, rfl⟩ := e.surjective x
    have hg : g z = z ^ (1 : ZMod p).val := by
      rw [ZMod.val_one'' hp.ne_one, pow_one]
      exact g.commutes ζ
    simpa only [one_smul] using
      (separableMuCoordinates_equivariant L p hRoot g 1 hg r).symm
  let f := separableKummerConjugationPullback L τ l hl
  let φ := separableKummerConjugationCoefficient L τ l hl n
  have hEval (g : Γ) (v : H) :
      cohomologyOneEvaluation Mu g (hTriv g) (primitiveKummerClassOfCharacter L p hζ v) =
        e (v (Additive.ofMul g)) := by
    apply e.symm.injective
    rw [e.symm_apply_apply]
    exact kummerEvaluationFunctional_map_primitiveCharacter L p hζ g v (hTriv g)
  have hMap (x : continuousCohomology 1 Mu) :
      cohomologyOneEvaluation Mu σ (hTriv σ) (ContinuousCohomology.map f φ 1 x) =
        φ (cohomologyOneEvaluation Mu (f σ) (hTriv (f σ)) x) := by
    obtain ⟨w, rfl⟩ := π_surjective Mu 1 x
    have hw : (ContinuousCohomology.map f φ 1) (π Mu 1 w) =
        π Mu 1 (cocyclesMap f φ 1 w) := ConcreteCategory.congr_hom (π_map f φ 1) w
    rw [hw]
    exact (cohomologyOneEvaluation_π Mu σ (hTriv σ) (cocyclesMap f φ 1 w)).trans
      ((crossedHomOfCocycle_map_apply f φ w σ).trans
        (congrArg φ (cohomologyOneEvaluation_π Mu (f σ) (hTriv (f σ)) w)).symm)
  have hClass : ContinuousCohomology.map f φ 1 (primitiveKummerClassOfCharacter L p hζ c) =
      primitiveKummerClassOfCharacter L p hζ d := by
    rw [hc, hd]
    exact separableKummerH1Class_conjugation L τ l hl n hpL a
  have hVal : e (d (Additive.ofMul σ)) = φ (e (c (Additive.ofMul (f σ)))) := by
    have h := hMap (primitiveKummerClassOfCharacter L p hζ c)
    rw [hClass, hEval, hEval] at h
    exact h
  let r := c (Additive.ofMul (f σ))
  have hζAct : l z = z ^ u.val := by
    rw [show z = algebraMap L Ω ζ from rfl, hl, hu, map_pow]
  have hValues : z ^ (d (Additive.ofMul σ)).val = l (z ^ r.val) := by
    let val (m : Mu) : Ω := ((show Additive Ωˣ from m.val).toMul : Ω)
    have h := congrArg val hVal
    change val (e (d (Additive.ofMul σ))) = l (val (e r)) at h
    change z ^ (d (Additive.ofMul σ)).val = l (z ^ r.val)
    rw [← separableMuCoordinates_apply_coe L p hRoot (d (Additive.ofMul σ)),
      ← separableMuCoordinates_apply_coe L p hRoot r]
    exact h
  have hPow : z ^ (d (Additive.ofMul σ)).val = z ^ (u * r).val := by
    rw [hValues, map_pow, hζAct, ← pow_mul, ZMod.val_mul]
    have hmod : u.val * r.val % p = u.val * r.val % orderOf z :=
      congrArg (fun n : ℕ => u.val * r.val % n) hRoot.eq_orderOf
    rw [hmod, pow_mod_orderOf]
  exact ZMod.val_injective p (hRoot.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hPow)

end JannsenWingberg.Arithmetic
