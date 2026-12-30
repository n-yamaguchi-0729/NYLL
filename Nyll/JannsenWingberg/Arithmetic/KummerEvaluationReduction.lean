/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.LocalTatePrimeTarget
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.PrimeCharacterPairing
public import Nyll.JannsenWingberg.Arithmetic.CupCoefficientComparison
public import Nyll.JannsenWingberg.Arithmetic.KummerEvaluation

/-! # Reduction of the character representing marked Kummer evaluation -/

public section

open CategoryTheory ClassFieldTheory.Brauer ClassFieldTower.Cohomology ClassFieldTower.ProP
open ContinuousCohomology LocalFieldTheory TopRep
open scoped ValuativeRel

namespace JannsenWingberg.Arithmetic

noncomputable section

universe u

/-- Reduce the values of an actual continuous residue-valued character. -/
@[expose] def reduceZModCharacter {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {m n : ℕ} (h : m ∣ n) (z : ContinuousH1ZMod (p := n) (G := G)) :
    ContinuousH1ZMod (p := m) (G := G) :=
  (⟨(ZMod.castHom h (ZMod m)).toAddMonoidHom, continuous_of_discreteTopology⟩ :
    ContinuousAddMonoidHom (ZMod n) (ZMod m)).comp z

attribute [local instance] separableAbsoluteGalois_locallyCompact

variable (K : Type u) [Field K]

local notation "Ω" => SeparableClosure K
local notation "Absolute" => Gal(Ω/K)
local notation "Z[" n "]" => trivialIntegralZModPLifted n Absolute
local notation "Mu[" n "]" => separableMuTopRep K n
local notation "idAbsolute" => ContinuousMonoidHom.id Absolute
local notation "κ" => ContinuousCohomology.map idAbsolute

/-- Changing coefficients commutes with passing from cocycles to cohomology. -/
theorem mapCoefficient_π {X Y : TopRep.{u} ℤ Absolute} (f : X ⟶ Y)
    (n : ℕ) (v : cocycles X n) :
    κ f n (π X n v) = π Y n (cocyclesMap idAbsolute f n v) :=
  ConcreteCategory.congr_hom (π_map idAbsolute f n) v

/-- Evaluate a homogeneous one-cocycle after restriction and a coefficient map. -/
theorem mappedOneCocycle_value {G J : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [LocallyCompactSpace J]
    (r : J →ₜ* G) {X : TopRep.{u} ℤ G} {Y : TopRep.{u} ℤ J}
    (f : TopRep.res r.toMonoidHom X ⟶ Y) (z : cocycles X 1) (a b : J) :
    ((homogeneousCochains Y).iCycles 1 (cocyclesMap r f 1 z)).val a b =
      f (((homogeneousCochains X).iCycles 1 z).val (r a) (r b)) := by
  change resolutionTupleHomeomorph J Y 2
    ((homogeneousCochains Y).iCycles 1 (cocyclesMap r f 1 z)).val ![a, b] = _
  rw [cochainOfMappedCocycle, resolutionTupleHomeomorph_cochainsMap]
  rfl

private theorem mappedCoefficientOneCocycle_value {X Y : TopRep.{u} ℤ Absolute}
    (f : X ⟶ Y) (z : cocycles X 1) (a b : Absolute) :
    ((homogeneousCochains Y).iCycles 1 (cocyclesMap idAbsolute f 1 z)).val a b =
      f (((homogeneousCochains X).iCycles 1 z).val a b) :=
  mappedOneCocycle_value idAbsolute f z a b

private theorem mappedCoefficientTwoCocycle_value {X Y : TopRep.{u} ℤ Absolute}
    (f : X ⟶ Y) (z : cocycles X 2) (a b c : Absolute) :
    ((homogeneousCochains Y).iCycles 2 (cocyclesMap idAbsolute f 2 z)).val a b c =
      f (((homogeneousCochains X).iCycles 2 z).val a b c) :=
  mappedRelativeCocycle_apply idAbsolute f z a b c

/-- Degree-one evaluation is natural in the coefficient representation. -/
theorem cohomologyOneEvaluation_mapCoefficient {X Y : TopRep.{u} ℤ Absolute}
    (f : X ⟶ Y) (g : Absolute) (hgX : ∀ x : X, X.ρ g x = x)
    (hgY : ∀ y : Y, Y.ρ g y = y) (v : continuousCohomology 1 X) :
    cohomologyOneEvaluation Y g hgY (κ f 1 v) = f (cohomologyOneEvaluation X g hgX v) := by
  obtain ⟨z, rfl⟩ := π_surjective X 1 v
  rw [mapCoefficient_π, cohomologyOneEvaluation_π, cohomologyOneEvaluation_π]
  exact mappedCoefficientOneCocycle_value K f z 1 g

local notation "cup[" m "]" =>
  cupOneOne (kummerScalarPairing K m) (kummerScalarPairing_continuous K m)
    (kummerScalarPairing_equivariant K m)

private theorem cup_reduceZModCharacter_inclusion (m n : ℕ+) (h : (m : ℕ) ∣ (n : ℕ))
    (a : ContinuousH1ZMod (p := n) (G := Absolute))
    (y : continuousCohomology 1 (Mu[m])) :
    κ (separableMuDvdInclusion K m n h) 2
      (cup[m] (integralCharacterClass (reduceZModCharacter h a)) y) =
    cup[n] (integralCharacterClass a) (κ (separableMuDvdInclusion K m n h) 1 y) := by
  let j := separableMuDvdInclusion K m n h
  obtain ⟨w, rfl⟩ := π_surjective (Mu[m]) 1 y
  change κ j 2
    (cup[m] (π (Z[m]) 1 (characterCrossedHom (reduceZModCharacter h a)).toCocycle)
      (π (Mu[m]) 1 w)) =
    cup[n] (π (Z[n]) 1 (characterCrossedHom a).toCocycle) (κ j 1 (π (Mu[m]) 1 w))
  rw [mapCoefficient_π, cupOneOne_π, mapCoefficient_π, cupOneOne_π]
  apply congrArg (π (Mu[n]) 2)
  apply cochain_cocycle_injective (Mu[n]) 2
  apply Subtype.ext
  ext s t r
  rw [mappedCoefficientTwoCocycle_value K j, iCycles_cupOneOneCocycle, iCycles_cupOneOneCocycle,
    cupOneOneCochain_apply, cupOneOneCochain_apply, mappedCoefficientOneCocycle_value K j]
  rw [CrossedHom.iCycles_toCocycle, CrossedHom.iCycles_toCocycle,
    CrossedHom.homogeneous_apply, CrossedHom.homogeneous_apply]
  let v := ((homogeneousCochains (Mu[m])).iCycles 1 w).val t r
  let l := ZMod.castHom h (ZMod (m : ℕ))
  let x := a (Additive.ofMul t) - a (Additive.ofMul s)
  change j (kummerScalarPairing K m
    (ULift.up (l (a (Additive.ofMul t)) - l (a (Additive.ofMul s)))) v) =
    kummerScalarPairing K n (ULift.up x) (j v)
  rw [← map_sub]
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective x
  change j (kummerScalarPairing K m (ULift.up (l x)) v) = _
  rw [← hk, map_intCast, kummerScalarPairing_intCast, kummerScalarPairing_intCast, map_zsmul]

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Inclusion of roots of unity is adjoint to reduction of characters in the Kummer pairing. -/
theorem kummerPairing_reduceZModCharacter_inclusion (m n : ℕ+)
    (h : (m : ℕ) ∣ (n : ℕ)) (hm : ((m : ℕ) : K) ≠ 0) (hn : ((n : ℕ) : K) ≠ 0)
    (a : ContinuousH1ZMod (p := n) (G := Absolute))
    (y : continuousCohomology 1 (Mu[m])) :
    primeCharacterKummerPairing K n hn (integralCharacterClass a)
      (κ (separableMuDvdInclusion K m n h) 1 y) =
    localKummerTraceDvdInclusion K m n h
      (primeCharacterKummerPairing K m hm (integralCharacterClass (reduceZModCharacter h a))
        y) := by
  change localKummerTrace K n hn
    (cup[n] (integralCharacterClass a) (κ (separableMuDvdInclusion K m n h) 1 y)) = _
  rw [← cup_reduceZModCharacter_inclusion K m n h a y, localKummerTrace_dvd K m n h hm hn]
  rfl

variable (p : ℕ) [Fact p.Prime]

local notation "pPos" => Nat.Prime.pos (Fact.out : p.Prime)
local notation "pSqPos" => pow_pos pPos 2
local notation "m" => (Subtype.mk p pPos : ℕ+)
local notation "n" => (Subtype.mk (p ^ 2) pSqPos : ℕ+)
local notation "hDiv" => dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)
local notation "j" => separableMuDvdInclusion K m n hDiv

private theorem traceInclusion_primeSquare_one :
    localKummerTraceDvdInclusion K m n hDiv 1 = (p : ZMod (p ^ 2)) := by
  apply zmodToRationalCircle_injective (p ^ 2) pSqPos
  calc
    _ = zmodToRationalCircle p pPos (1 : ZMod p) :=
      localKummerTraceDvdInclusion_rat K m n hDiv 1
    _ = (((1 : ℚ) / p : ℚ) : AddCircle (1 : ℚ)) := by
      simpa only [Int.cast_one] using zmodToRationalCircle_intCast p pPos 1
    _ = (((p : ℚ) / ((p ^ 2 : ℕ) : ℚ)) : AddCircle (1 : ℚ)) := by
      apply congrArg (fun x : ℚ => (x : AddCircle (1 : ℚ)))
      rw [Nat.cast_pow]
      field_simp [Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero]
    _ = _ := by
      simpa only [Int.cast_natCast] using
        (zmodToRationalCircle_intCast (p ^ 2) pSqPos (p : ℤ)).symm

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem primeSquareCoordinate_inclusion_one {ζ : Ω}
    (hζ₂ : IsPrimitiveRoot ζ (p ^ 2)) (hζ₁ : IsPrimitiveRoot (ζ ^ p) p) :
    j (separableMuCoordinates K p hζ₁ 1) =
      separableMuCoordinates K (p ^ 2) hζ₂ (p : ZMod (p ^ 2)) := by
  apply Subtype.ext
  apply Additive.toMul.injective
  apply Units.ext
  let z₁ := (hζ₁.isUnit (Fact.out : p.Prime).ne_zero).unit'
  let z₂ := (hζ₂.isUnit (pow_ne_zero 2 (Fact.out : p.Prime).ne_zero)).unit'
  let h₁ : IsPrimitiveRoot z₁ p := hζ₁.isUnit_unit' (Fact.out : p.Prime).ne_zero
  let h₂ : IsPrimitiveRoot z₂ (p ^ 2) :=
    hζ₂.isUnit_unit' (pow_ne_zero 2 (Fact.out : p.Prime).ne_zero)
  change ((h₁.zmodEquivZPowers (1 : ZMod p)).toMul.val : Ω) =
    ((h₂.zmodEquivZPowers (p : ZMod (p ^ 2))).toMul.val : Ω)
  calc
    _ = (ζ ^ p) ^ 1 := by
      have hv := congrArg (fun a : Additive (Subgroup.zpowers z₁) => (a.toMul.val : Ω))
        (h₁.zmodEquivZPowers_apply_natCast 1)
      rw [Nat.cast_one] at hv
      exact hv
    _ = _ := (pow_one _).trans
      (congrArg (fun a : Additive (Subgroup.zpowers z₂) => (a.toMul.val : Ω))
        (h₂.zmodEquivZPowers_apply_natCast p)).symm

private theorem primeSquareCoordinate_inclusion {ζ : Ω}
    (hζ₂ : IsPrimitiveRoot ζ (p ^ 2)) (hζ₁ : IsPrimitiveRoot (ζ ^ p) p) (a : Mu[p]) :
    (separableMuCoordinates K (p ^ 2) hζ₂).symm (j a) =
      localKummerTraceDvdInclusion K m n hDiv ((separableMuCoordinates K p hζ₁).symm a) := by
  let e₁ := separableMuCoordinates K p hζ₁
  let e₂ := separableMuCoordinates K (p ^ 2) hζ₂
  let i := j
  let J : Mu[p] →+ Mu[p ^ 2] := i.hom.toContinuousLinearMap.toLinearMap.toAddMonoidHom
  let T : ZMod p →+ ZMod (p ^ 2) := localKummerTraceDvdInclusion K m n hDiv
  let L := e₂.symm.toAddMonoidHom.comp (J.comp e₁.toAddMonoidHom)
  obtain ⟨x, rfl⟩ := e₁.surjective a
  change L x = T (e₁.symm (e₁ x))
  rw [e₁.symm_apply_apply]
  have hImage : L 1 = e₂.symm (e₂ (p : ZMod (p ^ 2))) :=
    congrArg e₂.symm (primeSquareCoordinate_inclusion_one K p hζ₂ hζ₁)
  have hTrace : T 1 = (p : ZMod (p ^ 2)) := traceInclusion_primeSquare_one K p
  have hOne : L 1 = T 1 := hImage.trans ((e₂.symm_apply_apply _).trans hTrace.symm)
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  have hCast : (k : ZMod p) = k • (1 : ZMod p) := by rw [zsmul_eq_mul, mul_one]
  rw [hCast, map_zsmul, map_zsmul, hOne]

/-- The value-level reduction of a character representing Kummer evaluation
at p² represents the same evaluation in the prime Kummer pairing. -/
theorem reduced_character_represents_kummerEvaluation [CharZero K] {ζ : Ω}
    (hζ₂ : IsPrimitiveRoot ζ (p ^ 2)) (hζ₁ : IsPrimitiveRoot (ζ ^ p) p)
    (g : Absolute) (hg₁ : ∀ x : Mu[p], (Mu[p]).ρ g x = x)
    (hg₂ : ∀ x : Mu[p ^ 2], (Mu[p ^ 2]).ρ g x = x)
    (z : ContinuousH1ZMod (p := p ^ 2) (G := Absolute))
    (hz : ∀ y, primeCharacterKummerPairing K n
      (Nat.cast_ne_zero.mpr (pow_ne_zero 2 (Fact.out : p.Prime).ne_zero))
      (integralCharacterClass z) y = kummerEvaluationFunctional K (p ^ 2) hζ₂ g hg₂ y) :
    ∀ y, primeCharacterKummerPairing K m (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      (integralCharacterClass (reduceZModCharacter hDiv z)) y =
        kummerEvaluationFunctional K p hζ₁ g hg₁ y := by
  intro y
  apply localKummerTraceDvdInclusion_injective K m n hDiv
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp₂K : ((p ^ 2 : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero 2 (Fact.out : p.Prime).ne_zero)
  let T : ZMod p →+ ZMod (p ^ 2) := localKummerTraceDvdInclusion K m n hDiv
  let e₁ := separableMuCoordinates K p hζ₁
  let e₂ := separableMuCoordinates K (p ^ 2) hζ₂
  let y₂ : continuousCohomology 1 (Mu[p ^ 2]) := κ j 1 y
  let q₂ : ZMod (p ^ 2) := primeCharacterKummerPairing K n hp₂K (integralCharacterClass z) y₂
  change T (primeCharacterKummerPairing K m hpK
    (integralCharacterClass (reduceZModCharacter hDiv z)) y) =
    T (kummerEvaluationFunctional K p hζ₁ g hg₁ y)
  have hCup : T (primeCharacterKummerPairing K m hpK
      (integralCharacterClass (reduceZModCharacter hDiv z)) y) = q₂ :=
    (kummerPairing_reduceZModCharacter_inclusion K m n hDiv hpK hp₂K z y).symm
  have hz₂ : q₂ = kummerEvaluationFunctional K (p ^ 2) hζ₂ g hg₂ y₂ := hz y₂
  let x := cohomologyOneEvaluation (Mu[p]) g hg₁ y
  have hEval : cohomologyOneEvaluation (Mu[p ^ 2]) g hg₂ y₂ = j x :=
    cohomologyOneEvaluation_mapCoefficient K j g hg₁ hg₂ y
  have hCoord : e₂.symm (j x) = T (e₁.symm x) := primeSquareCoordinate_inclusion K p hζ₂ hζ₁ x
  exact hCup.trans (hz₂.trans ((kummerEvaluationFunctional_apply K _ hζ₂ g hg₂ y₂).trans
    ((congrArg e₂.symm hEval).trans (hCoord.trans
      (congrArg T (kummerEvaluationFunctional_apply K p hζ₁ g hg₁ y).symm)))))

end

end JannsenWingberg.Arithmetic
