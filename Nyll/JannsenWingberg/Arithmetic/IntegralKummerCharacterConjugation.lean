/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PrimitiveRootKummerCoefficient
public import Nyll.JannsenWingberg.Arithmetic.CupCoefficientComparison
public import Nyll.JannsenWingberg.Arithmetic.KummerEvaluation
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.KummerConjugation
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.CoprimeEulerCharacters
public import Nyll.GaloisCohomology.Kummer.Concrete.FiniteCharacterEquiv

/-! # The original Kummer conjugation at every positive exponent -/

public section

namespace JannsenWingberg.Arithmetic

open CategoryTheory ClassFieldTheory.Brauer ClassFieldTower.ProP
open ClassFieldTower.Cohomology ContinuousCohomology KummerTheory

universe u

attribute [local instance] separableAbsoluteGalois_locallyCompact

variable (L : Type u) [Field L] (n : ℕ+)

local notation "Ω" => SeparableClosure L
local notation "Γ" => Gal(Ω/L)
local notation "H" => ContinuousH1ZMod (p := (n : ℕ)) (G := Γ)
local notation "Mu" => separableMuTopRep L n
local notation "Z" => trivialIntegralZModPLifted n Γ

/-- The characters normalized by the original primitive-root coefficient
transform under semilinear conjugation by that root's exponent, for arbitrary
positive n. This retains the same unit and the same closure automorphism. -/
theorem integralKummerCharacter_conjugation (hnL : ((n : ℕ) : L) ≠ 0)
    {ζ : L} (hζ : IsPrimitiveRoot ζ (n : ℕ))
    (τ : L ≃+* L) (l : Ω ≃+* Ω)
    (hl : ∀ x : L, l (algebraMap L Ω x) = algebraMap L Ω (τ x))
    (u : ZMod (n : ℕ)) (hu : τ ζ = ζ ^ u.val)
    (a : Lˣ) (c d : H)
    (hc : ContinuousCohomology.map (ContinuousMonoidHom.id Γ)
      (primitiveRootKummerTrivialIso L n hζ).hom 1 (integralCharacterClass c) =
        separableKummerH1Class L n hnL a)
    (hd : ContinuousCohomology.map (ContinuousMonoidHom.id Γ)
      (primitiveRootKummerTrivialIso L n hζ).hom 1 (integralCharacterClass d) =
        separableKummerH1Class L n hnL (Units.map τ.toMonoidHom a))
    (σ : Γ) :
    d (Additive.ofMul σ) = u * c (Additive.ofMul
      (separableKummerConjugationPullback L τ l hl σ)) := by
  let : NeZero (n : ℕ) := ⟨n.pos.ne'⟩
  let z := algebraMap L Ω ζ
  let hRoot : IsPrimitiveRoot z (n : ℕ) :=
    hζ.map_of_injective (algebraMap L Ω).injective
  let i := primitiveRootKummerTrivialIso L n hζ
  let idG := ContinuousMonoidHom.id Γ
  let ψ : TopRep.res idG Z ⟶ Mu := i.hom
  let κ (v : H) := ContinuousCohomology.map idG ψ 1 (integralCharacterClass v)
  have hbase : (primitiveRoots (n : ℕ) L).Nonempty :=
    ⟨ζ, (mem_primitiveRoots n.pos).mpr hζ⟩
  have hTriv (g : Γ) (x : Mu) : (Mu).ρ g x = x := by
    apply Subtype.ext
    apply Additive.toMul.injective
    exact nthRootsOfUnity_fixed (K := L) (L := Ω) n
      (nthRootsOfUnityInBase_of_primitiveRoots (K := L) (L := Ω) n hbase)
      g (show Additive Ωˣ from x.val).toMul (congrArg Additive.toMul x.property)
  have hEval (g : Γ) (v : H) :
      cohomologyOneEvaluation Mu g (hTriv g) (κ v) =
        ψ (ULift.up (v (Additive.ofMul g))) := by
    let w := (characterCrossedHom v).toCocycle
    change cohomologyOneEvaluation Mu g (hTriv g)
      (ContinuousCohomology.map idG ψ 1 (π Z 1 w)) = _
    have hw : ContinuousCohomology.map idG ψ 1 (π Z 1 w) =
        π Mu 1 (cocyclesMap idG ψ 1 w) := ConcreteCategory.congr_hom (π_map idG ψ 1) w
    rw [hw, cohomologyOneEvaluation_π, crossedHomOfCocycle_map_apply,
      crossedHomOfCocycle_toCocycle]
    rfl
  let f := separableKummerConjugationPullback L τ l hl
  let φ := separableKummerConjugationCoefficient L τ l hl n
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
  have hClass : ContinuousCohomology.map f φ 1 (κ c) = κ d := by
    rw [show κ c = separableKummerH1Class L n hnL a from hc,
      show κ d = separableKummerH1Class L n hnL (Units.map τ.toMonoidHom a) from hd]
    exact separableKummerH1Class_conjugation L τ l hl n hnL a
  have hVal : ψ (ULift.up (d (Additive.ofMul σ))) =
      φ (ψ (ULift.up (c (Additive.ofMul (f σ))))) := by
    have h := hMap (κ c)
    rw [hClass, hEval, hEval] at h
    exact h
  let r := c (Additive.ofMul (f σ))
  have hζAct : l z = z ^ u.val := by
    rw [show z = algebraMap L Ω ζ from rfl, hl, hu, map_pow]
  have hValues : z ^ (d (Additive.ofMul σ)).val = l (z ^ r.val) := by
    let val (m : Mu) : Ω := ((show Additive Ωˣ from m.val).toMul : Ω)
    have h := congrArg val hVal
    change val (ψ (ULift.up (d (Additive.ofMul σ)))) =
      l (val (ψ (ULift.up r))) at h
    have hLeft := primitiveRootKummerTrivialIso_hom_apply_coe L n hζ
      (d (Additive.ofMul σ))
    have hRight := primitiveRootKummerTrivialIso_hom_apply_coe L n hζ r
    exact hLeft.symm.trans (h.trans (congrArg l hRight))
  have hPow : z ^ (d (Additive.ofMul σ)).val = z ^ (u * r).val := by
    rw [hValues, map_pow, hζAct, ← pow_mul, ZMod.val_mul]
    have hmod : u.val * r.val % (n : ℕ) = u.val * r.val % orderOf z :=
      congrArg (fun k : ℕ => u.val * r.val % k) hRoot.eq_orderOf
    rw [hmod, pow_mod_orderOf]
  exact ZMod.val_injective (n : ℕ)
    (hRoot.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hPow)

end JannsenWingberg.Arithmetic
