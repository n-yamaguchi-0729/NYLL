/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.KummerEvaluationReduction
public import Nyll.JannsenWingberg.Arithmetic.IntegralCupTrace

/-! # Compatible-root reduction of the actual integral cup trace and Kummer evaluation -/

public section

open CategoryTheory ClassFieldTheory.Brauer ClassFieldTower.Cohomology ClassFieldTower.ProP
open ContinuousCohomology LocalFieldTheory TopRep
open scoped ValuativeRel

namespace JannsenWingberg.Arithmetic

noncomputable section

universe u

attribute [local instance] separableAbsoluteGalois_locallyCompact

variable (K : Type u) [Field K]

local notation "Ω" => SeparableClosure K
local notation "Absolute" => Gal(Ω/K)
local notation "Z[" n "]" => trivialIntegralZModPLifted n Absolute
local notation "Mu[" n "]" => separableMuTopRep K n
local notation "idAbsolute" => ContinuousMonoidHom.id Absolute
local notation "κ" => ContinuousCohomology.map idAbsolute

private theorem mapCoefficient_π {X Y : TopRep.{u} ℤ Absolute} (f : X ⟶ Y)
    (n : ℕ) (v : cocycles X n) :
    κ f n (π X n v) = π Y n (cocyclesMap idAbsolute f n v) :=
  ConcreteCategory.congr_hom (π_map idAbsolute f n) v

private theorem mappedOneCocycle_value {G J : Type u}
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

private theorem cohomologyOneEvaluation_mapCoefficient {X Y : TopRep.{u} ℤ Absolute}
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

private theorem kummerPairing_reduceZModCharacter_inclusion (m n : ℕ+)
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

section Divisibility

variable (m n : ℕ+) (h : (m : ℕ) ∣ (n : ℕ))

local instance integralDivisorExponentNeZero : NeZero (m : ℕ) := ⟨m.pos.ne'⟩

local instance integralDividendExponentNeZero : NeZero (n : ℕ) := ⟨n.pos.ne'⟩

private theorem traceInclusion_one_of_mul (d : ℕ) (hd : (n : ℕ) = d * (m : ℕ)) :
    localKummerTraceDvdInclusion K m n h 1 = (d : ZMod (n : ℕ)) := by
  apply zmodToRationalCircle_injective (n : ℕ) n.pos
  calc
    _ = zmodToRationalCircle (m : ℕ) m.pos (1 : ZMod (m : ℕ)) :=
      localKummerTraceDvdInclusion_rat K m n h 1
    _ = (((1 : ℚ) / (m : ℕ) : ℚ) : AddCircle (1 : ℚ)) := by
      simpa only [Int.cast_one] using zmodToRationalCircle_intCast (m : ℕ) m.pos 1
    _ = (((d : ℚ) / (n : ℕ) : ℚ) : AddCircle (1 : ℚ)) := by
      apply congrArg (fun x : ℚ => (x : AddCircle (1 : ℚ)))
      apply (div_eq_div_iff (Nat.cast_ne_zero.mpr m.pos.ne')
        (Nat.cast_ne_zero.mpr n.pos.ne')).mpr
      rw [one_mul]
      exact_mod_cast hd
    _ = _ := by
      simpa only [Int.cast_natCast] using
        (zmodToRationalCircle_intCast (n : ℕ) n.pos (d : ℤ)).symm

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem integralCoordinate_inclusion_one (d : ℕ) {ζ : Ω}
    (hζ₂ : IsPrimitiveRoot ζ (n : ℕ)) (hζ₁ : IsPrimitiveRoot (ζ ^ d) (m : ℕ)) :
    separableMuDvdInclusion K m n h (separableMuCoordinates K m hζ₁ 1) =
      separableMuCoordinates K n hζ₂ (d : ZMod (n : ℕ)) := by
  apply Subtype.ext
  apply Additive.toMul.injective
  apply Units.ext
  let z₁ := (hζ₁.isUnit m.pos.ne').unit'
  let z₂ := (hζ₂.isUnit n.pos.ne').unit'
  let h₁ : IsPrimitiveRoot z₁ (m : ℕ) := hζ₁.isUnit_unit' m.pos.ne'
  let h₂ : IsPrimitiveRoot z₂ (n : ℕ) := hζ₂.isUnit_unit' n.pos.ne'
  change ((h₁.zmodEquivZPowers (1 : ZMod (m : ℕ))).toMul.val : Ω) =
    ((h₂.zmodEquivZPowers (d : ZMod (n : ℕ))).toMul.val : Ω)
  calc
    _ = (ζ ^ d) ^ 1 := by
      have hv := congrArg (fun a : Additive (Subgroup.zpowers z₁) => (a.toMul.val : Ω))
        (h₁.zmodEquivZPowers_apply_natCast 1)
      rw [Nat.cast_one] at hv
      exact hv
    _ = _ := (pow_one _).trans
      (congrArg (fun a : Additive (Subgroup.zpowers z₂) => (a.toMul.val : Ω))
        (h₂.zmodEquivZPowers_apply_natCast d)).symm

private theorem integralCoordinate_inclusion (d : ℕ) (hd : (n : ℕ) = d * (m : ℕ))
    {ζ : Ω} (hζ₂ : IsPrimitiveRoot ζ (n : ℕ))
    (hζ₁ : IsPrimitiveRoot (ζ ^ d) (m : ℕ)) (a : Mu[(m : ℕ)]) :
    (separableMuCoordinates K n hζ₂).symm (separableMuDvdInclusion K m n h a) =
      localKummerTraceDvdInclusion K m n h ((separableMuCoordinates K m hζ₁).symm a) := by
  let e₁ := separableMuCoordinates K m hζ₁
  let e₂ := separableMuCoordinates K n hζ₂
  let i := separableMuDvdInclusion K m n h
  let J : Mu[(m : ℕ)] →+ Mu[(n : ℕ)] :=
    i.hom.toContinuousLinearMap.toLinearMap.toAddMonoidHom
  let T : ZMod (m : ℕ) →+ ZMod (n : ℕ) := localKummerTraceDvdInclusion K m n h
  let L := e₂.symm.toAddMonoidHom.comp (J.comp e₁.toAddMonoidHom)
  obtain ⟨x, rfl⟩ := e₁.surjective a
  change L x = T (e₁.symm (e₁ x))
  rw [e₁.symm_apply_apply]
  have hImage : L 1 = e₂.symm (e₂ (d : ZMod (n : ℕ))) :=
    congrArg e₂.symm (integralCoordinate_inclusion_one K m n h d hζ₂ hζ₁)
  have hTrace : T 1 = (d : ZMod (n : ℕ)) := traceInclusion_one_of_mul K m n h d hd
  have hOne : L 1 = T 1 := hImage.trans ((e₂.symm_apply_apply _).trans hTrace.symm)
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  have hCast : (k : ZMod (m : ℕ)) = k • (1 : ZMod (m : ℕ)) := by
    rw [zsmul_eq_mul, mul_one]
  rw [hCast, map_zsmul, map_zsmul, hOne]

/-- Reduction of the actual character cup agrees exactly with reduction of its
local invariant when both traces use the specified compatible primitive roots.
The character reductions, coefficient inclusion and local traces are the
original ones, for every divisibility of positive cyclic exponents. -/
theorem integralH2TraceAtPrimitiveRoot_cup_reduceZModCharacter [CharZero K]
    (d : ℕ) (hd : (n : ℕ) = d * (m : ℕ)) {ζ : K}
    (hζ₂ : IsPrimitiveRoot ζ (n : ℕ)) (hζ₁ : IsPrimitiveRoot (ζ ^ d) (m : ℕ))
    (a b : ContinuousH1ZMod (p := (n : ℕ)) (G := Absolute)) :
    (ZMod.castHom h (ZMod (m : ℕ)))
        (integralH2TraceAtPrimitiveRoot K n (Nat.cast_ne_zero.mpr n.pos.ne') hζ₂
          (continuousH1CupProductLifted (p := (n : ℕ)) (G := Absolute) a b)) =
      integralH2TraceAtPrimitiveRoot K m (Nat.cast_ne_zero.mpr m.pos.ne') hζ₁
        (continuousH1CupProductLifted (p := (m : ℕ)) (G := Absolute)
          (reduceZModCharacter h a) (reduceZModCharacter h b)) := by
  let l := ZMod.castHom h (ZMod (m : ℕ))
  let T : ZMod (m : ℕ) →+ ZMod (n : ℕ) := localKummerTraceDvdInclusion K m n h
  let j := separableMuDvdInclusion K m n h
  let φ₁ := (primitiveRootKummerTrivialIso K m hζ₁).hom
  let φ₂ := (primitiveRootKummerTrivialIso K n hζ₂).hom
  let ζΩ := algebraMap K Ω ζ
  have eζ₂ : IsPrimitiveRoot ζΩ (n : ℕ) :=
    hζ₂.map_of_injective (f := algebraMap K Ω) (algebraMap K Ω).injective
  have eζ₁ : IsPrimitiveRoot (ζΩ ^ d) (m : ℕ) := by
    simpa only [ζΩ, map_pow] using
      hζ₁.map_of_injective (f := algebraMap K Ω) (algebraMap K Ω).injective
  let e₁ := separableMuCoordinates K m eζ₁
  let e₂ := separableMuCoordinates K n eζ₂
  have hT (x : ZMod (n : ℕ)) : T (l x) = d • x := by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    rw [map_intCast]
    have hCast : (k : ZMod (m : ℕ)) = k • (1 : ZMod (m : ℕ)) := by
      rw [zsmul_eq_mul, mul_one]
    rw [hCast, map_zsmul, traceInclusion_one_of_mul K m n h d hd,
      zsmul_eq_mul, nsmul_eq_mul]
    exact mul_comm _ _
  have hφ₁ (x : ZMod (m : ℕ)) : φ₁ (ULift.up x) = e₁ x := by
    apply Subtype.ext
    apply Additive.toMul.injective
    apply Units.ext
    calc
      _ = (algebraMap K Ω (ζ ^ d)) ^ x.val :=
        primitiveRootKummerTrivialIso_hom_apply_coe K m hζ₁ x
      _ = (ζΩ ^ d) ^ x.val := by rw [map_pow]
      _ = _ := (separableMuCoordinates_apply_coe K m eζ₁ x).symm
  have hφ₂ (x : ZMod (n : ℕ)) : φ₂ (ULift.up x) = e₂ x := by
    apply Subtype.ext
    apply Additive.toMul.injective
    apply Units.ext
    exact (primitiveRootKummerTrivialIso_hom_apply_coe K n hζ₂ x).trans
      (separableMuCoordinates_apply_coe K n eζ₂ x).symm
  have hCoeff (x : ZMod (n : ℕ)) : j (φ₁ (ULift.up (l x))) = φ₂ (ULift.up (d • x)) := by
    rw [hφ₁, hφ₂]
    apply e₂.symm.injective
    rw [e₂.symm_apply_apply]
    exact (integralCoordinate_inclusion K m n h d hd eζ₂ eζ₁ (e₁ (l x))).trans
      ((congrArg T (e₁.symm_apply_apply (l x))).trans (hT x))
  have hClass :
      κ j 1 (κ φ₁ 1 (integralCharacterClass (reduceZModCharacter h b))) =
        κ φ₂ 1 (integralCharacterClass (d • b)) := by
    change κ j 1 (κ φ₁ 1
        (π (Z[(m : ℕ)]) 1 (characterCrossedHom (reduceZModCharacter h b)).toCocycle)) =
      κ φ₂ 1 (π (Z[(n : ℕ)]) 1 (characterCrossedHom (d • b)).toCocycle)
    rw [mapCoefficient_π, mapCoefficient_π, mapCoefficient_π]
    apply congrArg (π (Mu[(n : ℕ)]) 1)
    apply cochain_cocycle_injective (Mu[(n : ℕ)]) 1
    apply Subtype.ext
    ext g t
    have hOuter := mappedOneCocycle_value (G := Absolute) (J := Absolute)
      idAbsolute (X := Mu[(m : ℕ)]) (Y := Mu[(n : ℕ)]) j
      (cocyclesMap idAbsolute φ₁ 1
        (characterCrossedHom (reduceZModCharacter h b)).toCocycle) g t
    have hInner := mapped_integralCharacterCocycle_value (m : ℕ)
      (G := Absolute) (M := Mu[(m : ℕ)]) φ₁ (reduceZModCharacter h b) g t
    have hRight := mapped_integralCharacterCocycle_value (n : ℕ)
      (G := Absolute) (M := Mu[(n : ℕ)]) φ₂ (d • b) g t
    have hSmul := ContinuousAddMonoidHom.nsmul_apply b d (Additive.ofMul (g⁻¹ * t))
    exact hOuter.trans ((congrArg j hInner).trans
      ((hCoeff (b (Additive.ofMul (g⁻¹ * t)))).trans
        (hRight.trans
          (congrArg (fun x : ZMod (n : ℕ) => φ₂ (ULift.up x)) hSmul)).symm))
  apply localKummerTraceDvdInclusion_injective K m n h
  change T (l (integralH2TraceAtPrimitiveRoot K n _ hζ₂
      (continuousH1CupProductLifted (p := (n : ℕ)) (G := Absolute) a b))) =
    T (integralH2TraceAtPrimitiveRoot K m _ hζ₁
      (continuousH1CupProductLifted (p := (m : ℕ)) (G := Absolute)
        (reduceZModCharacter h a) (reduceZModCharacter h b)))
  calc
    _ = d • integralH2TraceAtPrimitiveRoot K n _ hζ₂
        (continuousH1CupProductLifted (p := (n : ℕ)) (G := Absolute) a b) := hT _
    _ = integralH2TraceAtPrimitiveRoot K n _ hζ₂
        (continuousH1CupProductLifted (p := (n : ℕ)) (G := Absolute) a (d • b)) := by
      rw [map_nsmul, map_nsmul]
    _ = primeCharacterKummerPairing K n (Nat.cast_ne_zero.mpr n.pos.ne')
        (integralCharacterClass a) (κ φ₂ 1 (integralCharacterClass (d • b))) :=
      integralH2TraceAtPrimitiveRoot_cup_eq_kummerPairing K n _ hζ₂ a (d • b)
    _ = primeCharacterKummerPairing K n (Nat.cast_ne_zero.mpr n.pos.ne')
        (integralCharacterClass a)
        (κ j 1 (κ φ₁ 1 (integralCharacterClass (reduceZModCharacter h b)))) := by
      rw [hClass]
    _ = T (primeCharacterKummerPairing K m (Nat.cast_ne_zero.mpr m.pos.ne')
        (integralCharacterClass (reduceZModCharacter h a))
        (κ φ₁ 1 (integralCharacterClass (reduceZModCharacter h b)))) :=
      kummerPairing_reduceZModCharacter_inclusion K m n h
        (Nat.cast_ne_zero.mpr m.pos.ne') (Nat.cast_ne_zero.mpr n.pos.ne') a _
    _ = _ := congrArg T
      (integralH2TraceAtPrimitiveRoot_cup_eq_kummerPairing K m _ hζ₁
        (reduceZModCharacter h a) (reduceZModCharacter h b)).symm

end Divisibility

variable (q : ℕ+)

local notation "qNat" => (q : ℕ)

local notation "qPos" => q.pos
local notation "qSqPos" => pow_pos qPos 2
local notation "m" => q
local notation "n" => (Subtype.mk (qNat ^ 2) qSqPos : ℕ+)
local notation "hDiv" => dvd_pow_self qNat (by decide : (2 : ℕ) ≠ 0)
local notation "j" => separableMuDvdInclusion K m n hDiv

local instance integralEvaluationExponentNeZero : NeZero qNat := ⟨q.pos.ne'⟩

local instance integralEvaluationSquareNeZero : NeZero (qNat ^ 2) := ⟨pow_ne_zero _ q.pos.ne'⟩

/-- The value-level reduction of a character representing Kummer evaluation
at n² represents the same evaluation in the original n-th Kummer pairing. -/
theorem integralReduced_character_represents_kummerEvaluation [CharZero K] {ζ : Ω}
    (hζ₂ : IsPrimitiveRoot ζ (qNat ^ 2)) (hζ₁ : IsPrimitiveRoot (ζ ^ qNat) qNat)
    (g : Absolute) (hg₁ : ∀ x : Mu[qNat], (Mu[qNat]).ρ g x = x)
    (hg₂ : ∀ x : Mu[qNat ^ 2], (Mu[qNat ^ 2]).ρ g x = x)
    (z : ContinuousH1ZMod (p := qNat ^ 2) (G := Absolute))
    (hz : ∀ y, primeCharacterKummerPairing K n
      (Nat.cast_ne_zero.mpr (pow_ne_zero 2 q.pos.ne'))
      (integralCharacterClass z) y = kummerEvaluationFunctional K (qNat ^ 2) hζ₂ g hg₂ y) :
    ∀ y, primeCharacterKummerPairing K m (Nat.cast_ne_zero.mpr q.pos.ne')
      (integralCharacterClass (reduceZModCharacter hDiv z)) y =
        kummerEvaluationFunctional K qNat hζ₁ g hg₁ y := by
  intro y
  apply localKummerTraceDvdInclusion_injective K m n hDiv
  have hpK : (qNat : K) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hp₂K : ((qNat ^ 2 : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero 2 q.pos.ne')
  let T : ZMod qNat →+ ZMod (qNat ^ 2) := localKummerTraceDvdInclusion K m n hDiv
  let e₁ := separableMuCoordinates K qNat hζ₁
  let e₂ := separableMuCoordinates K (qNat ^ 2) hζ₂
  let y₂ : continuousCohomology 1 (Mu[qNat ^ 2]) := κ j 1 y
  let q₂ : ZMod (qNat ^ 2) := primeCharacterKummerPairing K n hp₂K (integralCharacterClass z) y₂
  change T (primeCharacterKummerPairing K m hpK
    (integralCharacterClass (reduceZModCharacter hDiv z)) y) =
    T (kummerEvaluationFunctional K qNat hζ₁ g hg₁ y)
  have hCup : T (primeCharacterKummerPairing K m hpK
      (integralCharacterClass (reduceZModCharacter hDiv z)) y) = q₂ :=
    (kummerPairing_reduceZModCharacter_inclusion K m n hDiv hpK hp₂K z y).symm
  have hz₂ : q₂ = kummerEvaluationFunctional K (qNat ^ 2) hζ₂ g hg₂ y₂ := hz y₂
  let x := cohomologyOneEvaluation (Mu[qNat]) g hg₁ y
  have hEval : cohomologyOneEvaluation (Mu[qNat ^ 2]) g hg₂ y₂ = j x :=
    cohomologyOneEvaluation_mapCoefficient K j g hg₁ hg₂ y
  have hCoord : e₂.symm (j x) = T (e₁.symm x) :=
    integralCoordinate_inclusion K m n hDiv qNat
      (by change qNat ^ 2 = qNat * qNat; exact pow_two qNat) hζ₂ hζ₁ x
  exact hCup.trans (hz₂.trans ((kummerEvaluationFunctional_apply K _ hζ₂ g hg₂ y₂).trans
    ((congrArg e₂.symm hEval).trans (hCoord.trans
      (congrArg T (kummerEvaluationFunctional_apply K qNat hζ₁ g hg₁ y).symm)))))

end

end JannsenWingberg.Arithmetic
