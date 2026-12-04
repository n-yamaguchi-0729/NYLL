/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.InvariantTransport
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.KummerConjugation
public import Nyll.JannsenWingberg.Arithmetic.KummerEvaluationReduction
import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.LocalTatePerfectness
import Nyll.GaloisCohomology.Topology.DiscreteOriginalH2Naturality

/-! # Semilinear conjugation of local Kummer evaluation and pairings -/

public section

noncomputable section

open CategoryTheory ClassFieldTheory.Brauer ClassFieldTower.Cohomology ClassFieldTower.ProP
open ContinuousCohomology KummerTheory LocalClassFieldTheory LocalFieldTheory TopRep
open scoped ValuativeRel ContRepresentation

namespace JannsenWingberg.Arithmetic

universe u

attribute [local instance] separableAbsoluteGalois_locallyCompact

variable (K : Type u) [Field K]

local notation "Ω" => SeparableClosure K
local notation "Absolute" => Gal(Ω/K)
local notation "Mu[" n "]" => separableMuTopRep K n
local notation "Z[" n "]" => trivialIntegralZModPLifted n Absolute

private theorem conjugation_apply_commutes (τ : K ≃+* K) (j : Ω ≃+* Ω)
    (hj : ∀ k : K, j (algebraMap K Ω k) = algebraMap K Ω (τ k))
    (g : Absolute) (x : Ω) :
    j (separableKummerConjugationPullback K τ j hj g x) = g (j x) := by
  let c := semilinearGaloisConjugateContinuousEquiv τ j hj
  have h := congrArg (fun γ : Absolute => γ (j x)) (c.apply_symm_apply g)
  change c (c.symm g) (j x) = g (j x) at h
  rw [semilinearGaloisConjugateContinuousEquiv_apply, semilinearGaloisConjugate_apply,
    j.symm_apply_apply] at h
  exact h

private def pullbackIntegralCharacter (r : Absolute →ₜ* Absolute) {n : ℕ}
    (z : ContinuousH1ZMod (p := n) (G := Absolute)) : ContinuousH1ZMod (p := n) (G := Absolute) :=
  z.comp ⟨r.toMonoidHom.toAdditive, r.continuous_toFun⟩

private theorem character_zsmul_apply {n : ℕ}
    (z : ContinuousH1ZMod (p := n) (G := Absolute)) (m : ℤ) (g : Additive Absolute) :
    (m • z) g = m • z g := by
  let ev : ContinuousH1ZMod (p := n) (G := Absolute) →+ ZMod n :=
    { toFun := fun f => f g
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact map_zsmul ev m z

private def trivialIntegralPullbackCoefficient (r : Absolute →ₜ* Absolute) (n : ℕ) :
    TopRep.res r.toMonoidHom (Z[n]) ⟶ Z[n] := TopRep.ofHom (.id (π₁ := (Z[n]).ρ))

private theorem mappedOneCocycle_value {X Y : TopRep.{u} ℤ Absolute} (r : Absolute →ₜ* Absolute)
    (f : TopRep.res r.toMonoidHom X ⟶ Y) (z : cocycles X 1) (a b : Absolute) :
    ((homogeneousCochains Y).iCycles 1 (cocyclesMap r f 1 z)).val a b =
      f (((homogeneousCochains X).iCycles 1 z).val (r a) (r b)) := by
  change resolutionTupleHomeomorph Absolute Y 2
    ((homogeneousCochains Y).iCycles 1 (cocyclesMap r f 1 z)).val ![a, b] = _
  rw [cochainOfMappedCocycle, resolutionTupleHomeomorph_cochainsMap]
  rfl

private theorem map_cocycleClass {X Y : TopRep.{u} ℤ Absolute} (r : Absolute →ₜ* Absolute)
    (f : TopRep.res r.toMonoidHom X ⟶ Y) (d : ℕ) (z : cocycles X d) :
    ContinuousCohomology.map r f d (π X d z) = π Y d (cocyclesMap r f d z) :=
  ConcreteCategory.congr_hom (π_map r f d) z

private theorem integralCharacterClass_pullback (r : Absolute →ₜ* Absolute) {n : ℕ}
    (z : ContinuousH1ZMod (p := n) (G := Absolute)) :
    ContinuousCohomology.map r (trivialIntegralPullbackCoefficient K r n) 1
      (integralCharacterClass z) = integralCharacterClass (pullbackIntegralCharacter K r z) := by
  let f := trivialIntegralPullbackCoefficient K r n
  change ContinuousCohomology.map r f 1 (π (Z[n]) 1 (characterCrossedHom z).toCocycle) =
    π (Z[n]) 1 (characterCrossedHom (pullbackIntegralCharacter K r z)).toCocycle
  rw [map_cocycleClass K r f]
  apply congrArg (π (Z[n]) 1)
  apply cochain_cocycle_injective (Z[n]) 1
  apply Subtype.ext
  ext a b
  rw [mappedOneCocycle_value K r f, CrossedHom.iCycles_toCocycle, CrossedHom.iCycles_toCocycle,
    CrossedHom.homogeneous_apply, CrossedHom.homogeneous_apply]
  rfl

private theorem cohomologyOneEvaluation_map {X Y : TopRep.{u} ℤ Absolute}
    (r : Absolute →ₜ* Absolute) (f : TopRep.res r.toMonoidHom X ⟶ Y) (a : Absolute)
    (ha : ∀ x : X, X.ρ (r a) x = x) (hb : ∀ x : Y, Y.ρ a x = x)
    (y : continuousCohomology 1 X) :
    cohomologyOneEvaluation Y a hb (ContinuousCohomology.map r f 1 y) =
      f (cohomologyOneEvaluation X (r a) ha y) := by
  obtain ⟨z, rfl⟩ := π_surjective X 1 y
  rw [map_cocycleClass K r f, cohomologyOneEvaluation_π, cohomologyOneEvaluation_π]
  change ((homogeneousCochains Y).iCycles 1 (cocyclesMap r f 1 z)).val 1 a =
    f (((homogeneousCochains X).iCycles 1 z).val 1 (r a))
  rw [mappedOneCocycle_value K, map_one]

private theorem conjugateRoot_coordinate (j : Ω ≃+* Ω) (n : ℕ+) [NeZero (n : ℕ)] {ζ : Ω}
    (hζ : IsPrimitiveRoot ζ (n : ℕ)) (β : ZMod (n : ℕ)) (hβ : j ζ = ζ ^ β.val)
    (x : Mu[n]) :
    (separableMuCoordinates K n hζ).symm (separableKummerConjugateRoots K j n x) =
      β * (separableMuCoordinates K n hζ).symm x := by
  let e := separableMuCoordinates K n hζ
  let f := separableKummerConjugateRoots K j n
  have hOne : f (e (1 : ZMod (n : ℕ))) = e β := by
    apply Subtype.ext
    apply Additive.toMul.injective
    apply Units.ext
    let w := (hζ.isUnit (NeZero.ne (n : ℕ))).unit'
    let hw : IsPrimitiveRoot w (n : ℕ) := hζ.isUnit_unit' (NeZero.ne (n : ℕ))
    let val (x : Additive (Subgroup.zpowers w)) : Ω := (x.toMul.val : Ω)
    change j (val (hw.zmodEquivZPowers 1)) = val (hw.zmodEquivZPowers β)
    have h₁ := congrArg val (hw.zmodEquivZPowers_apply_natCast 1)
    rw [Nat.cast_one] at h₁
    change val (hw.zmodEquivZPowers 1) = ζ ^ 1 at h₁
    have h₂ := congrArg val (hw.zmodEquivZPowers_apply_natCast β.val)
    rw [ZMod.natCast_zmod_val] at h₂
    change val (hw.zmodEquivZPowers β) = ζ ^ β.val at h₂
    rw [h₁, h₂, pow_one, hβ]
  obtain ⟨a, rfl⟩ := e.surjective x
  change e.symm (f (e a)) = β * e.symm (e a)
  rw [e.symm_apply_apply]
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective a
  have hm : (m : ZMod (n : ℕ)) = m • (1 : ZMod (n : ℕ)) := by rw [zsmul_eq_mul, mul_one]
  conv_lhs => rw [hm, map_zsmul, map_zsmul, hOne, map_zsmul, e.symm_apply_apply]
  rw [zsmul_eq_mul, mul_comm]

/-- In primitive-root coordinates semilinear conjugation multiplies the actual
evaluation by the exponent with which the lift acts on the root. -/
theorem kummerEvaluationFunctional_conjugation (τ : K ≃+* K) (j : Ω ≃+* Ω)
    (hj : ∀ k : K, j (algebraMap K Ω k) = algebraMap K Ω (τ k))
    (n : ℕ+) [NeZero (n : ℕ)] {ζ : Ω} (hζ : IsPrimitiveRoot ζ (n : ℕ))
    (β : ZMod (n : ℕ)) (hβ : j ζ = ζ ^ β.val) (a : Absolute)
    (ha : ∀ x : Mu[n], (Mu[n]).ρ a x = x)
    (ha' : ∀ x : Mu[n], (Mu[n]).ρ (separableKummerConjugationPullback K τ j hj a) x = x)
    (y : continuousCohomology 1 Mu[n]) :
    kummerEvaluationFunctional K n hζ a ha
      (ContinuousCohomology.map (separableKummerConjugationPullback K τ j hj)
        (separableKummerConjugationCoefficient K τ j hj n) 1 y) =
      β * kummerEvaluationFunctional K n hζ
        (separableKummerConjugationPullback K τ j hj a) ha' y := by
  let r := separableKummerConjugationPullback K τ j hj
  let k := separableKummerConjugationCoefficient K τ j hj n
  let e := separableMuCoordinates K n hζ
  change e.symm (cohomologyOneEvaluation (Mu[n]) a ha (ContinuousCohomology.map r k 1 y)) =
    β * e.symm (cohomologyOneEvaluation (Mu[n]) (r a) ha' y)
  rw [cohomologyOneEvaluation_map K r k a ha' ha]
  exact conjugateRoot_coordinate K j n hζ β hβ _

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The local Kummer trace is invariant under the semilinear action of an automorphism
of the local field and its chosen separable closure. -/
theorem localKummerTrace_conjugation (τ : K ≃+* K) (j : Ω ≃+* Ω)
    (hj : ∀ k : K, j (algebraMap K Ω k) = algebraMap K Ω (τ k))
    (hτ : SemilinearValuationCompatible K K τ)
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0) (x : continuousCohomology 2 Mu[n]) :
    localKummerTrace K n hn (ContinuousCohomology.map
      (separableKummerConjugationPullback K τ j hj)
      (separableKummerConjugationCoefficient K τ j hj n) 2 x) =
      localKummerTrace K n hn x := by
  let r := separableKummerConjugationPullback K τ j hj
  let k := separableKummerConjugationCoefficient K τ j hj n
  let U := galoisUnitsRep K Ω
  let i : Mu[n] ⟶ U := separableMuInclusion K n
  let hu := conjugation_apply_commutes K τ j hj
  let ju : TopRep.res r.toMonoidHom U ⟶ U := galoisUnitsMap r j.toRingHom hu
  let f : TopRep.res r.toMonoidHom Mu[n] ⟶ U := k ≫ i
  let idG := ContinuousMonoidHom.id Absolute
  have h₁ := map_comp_eq_apply r idG r k i f (fun _ => rfl) (fun _ => rfl) 2 x
  have h₂ := map_comp_eq_apply idG r r i ju f (fun _ => rfl) (fun _ => rfl) 2 x
  have hmap : separableMuH2ToBr K n (ContinuousCohomology.map r k 2 x) =
      restrictOfEmbedding r j.toRingHom hu (separableMuH2ToBr K n x) := by
    rw [separableMuH2ToBr_apply, separableMuH2ToBr_apply]
    exact h₁.trans h₂.symm
  apply zmodToRationalCircle_injective n n.pos
  change zmodToRationalCircle n n.pos (localKummerTrace K n hn (ContinuousCohomology.map r k 2 x)) =
    zmodToRationalCircle n n.pos (localKummerTrace K n hn x)
  rw [zmodToRationalCircle_localKummerTrace, zmodToRationalCircle_localKummerTrace, hmap]
  rw [restrictOfEmbedding_eq_of_extends τ.toRingHom r j.toRingHom hj hu]
  exact localBrauerInvariant_ringEquiv τ hτ j hj _

/-- Transporting the original continuous character and Kummer argument together
leaves their scalar Kummer pairing unchanged. -/
theorem primeCharacterKummerPairing_conjugation (τ : K ≃+* K) (j : Ω ≃+* Ω)
    (hj : ∀ k : K, j (algebraMap K Ω k) = algebraMap K Ω (τ k))
    (hτ : SemilinearValuationCompatible K K τ)
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0) (z : ContinuousH1ZMod (p := (n : ℕ)) (G := Absolute))
    (y : continuousCohomology 1 Mu[n]) :
    let r := separableKummerConjugationPullback K τ j hj
    let z' := z.comp ⟨r.toMonoidHom.toAdditive, r.continuous_toFun⟩
    primeCharacterKummerPairing K n hn (integralCharacterClass z')
      (ContinuousCohomology.map r (separableKummerConjugationCoefficient K τ j hj n) 1 y) =
        primeCharacterKummerPairing K n hn (integralCharacterClass z) y := by
  intro r z'
  let f := trivialIntegralPullbackCoefficient K r n
  let k := separableKummerConjugationCoefficient K τ j hj n
  let q := kummerScalarPairing K n
  let hq := kummerScalarPairing_continuous K n
  let he := kummerScalarPairing_equivariant K n
  have hCoeffs (a : Z[n]) (b : Mu[n]) : k (q a b) = q (f a) (k b) := by
    obtain ⟨m, hm⟩ := ZMod.intCast_surjective (show ULift (ZMod (n : ℕ)) from a).down
    have ha : a = ULift.up (m : ZMod (n : ℕ)) := ULift.ext hm.symm
    change k (q a b) = q a (k b)
    rw [ha, kummerScalarPairing_intCast, kummerScalarPairing_intCast, map_zsmul]
  change localKummerTrace K n hn (cupOneOne q hq he
      (integralCharacterClass (pullbackIntegralCharacter K r z))
        (ContinuousCohomology.map r k 1 y)) =
    localKummerTrace K n hn (cupOneOne q hq he (integralCharacterClass z) y)
  rw [← integralCharacterClass_pullback K r z,
    ← map_cupOneOne q hq he r f k k q hq he hCoeffs]
  exact localKummerTrace_conjugation K τ j hj hτ n hn _

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem integralCharacterClass_inj {n : ℕ}
    {a b : ContinuousH1ZMod (p := n) (G := Absolute)}
    (h : integralCharacterClass a = integralCharacterClass b) : a = b := by
  apply ContinuousAddMonoidHom.ext
  intro g
  have hFixed : ∀ x : Z[n], (Z[n]).ρ g.toMul x = x := fun _ => rfl
  let ev := cohomologyOneEvaluation (Z[n]) g.toMul hFixed
  have he := congrArg ev h
  change ev (π (Z[n]) 1 (characterCrossedHom a).toCocycle) =
    ev (π (Z[n]) 1 (characterCrossedHom b).toCocycle) at he
  dsimp only [ev] at he
  rw [cohomologyOneEvaluation_π, cohomologyOneEvaluation_π,
    crossedHomOfCocycle_toCocycle, crossedHomOfCocycle_toCocycle] at he
  exact congrArg ULift.down he

private theorem primeCharacterKummerPairing_inj (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    {x x' : continuousCohomology 1 (Z[n])}
    (h : ∀ y, primeCharacterKummerPairing K n hn x y = primeCharacterKummerPairing K n hn x' y) :
    x = x' := by
  let A := Z[n]
  let M := Mu[n]
  let D := discreteLinearDual A M
  let d : D ≅ M := primeCharacterDualIso K n
  let : NeZero (n : ℕ) := ⟨n.pos.ne'⟩
  let : Finite A := inferInstanceAs (Finite (ULift.{u} (ZMod (n : ℕ))))
  let : DiscreteTopology A := inferInstanceAs (DiscreteTopology (ULift.{u} (ZMod (n : ℕ))))
  have hA : Continuous (fun ga : Absolute × A => A.ρ ga.1 ga.2) := continuous_snd
  have hAnn (a : A) : (n : ℕ) • a = 0 := by
    apply ULift.ext
    exact ZModModule.char_nsmul_eq_zero (n := (n : ℕ)) a.down
  apply (localTatePairingAdjoints_bijective K n A hn hA hAnn).2.1.injective
  apply AddMonoidHom.ext
  intro y
  let idG := ContinuousMonoidHom.id Absolute
  let ev := discreteLinearDualIntEvaluation A M
  let evC := discreteLinearDualIntEvaluation_continuous A M
  let evE := discreteLinearDualIntEvaluation_equivariant A M
  let q := kummerScalarPairing K n
  let hq := kummerScalarPairing_continuous K n
  let he := kummerScalarPairing_equivariant K n
  have hscalar (v : continuousCohomology 1 A) :
      localTatePairingOneAdjoint K n A hn v y =
        primeCharacterKummerPairing K n hn v (ContinuousCohomology.map idG d.hom 1 y) := by
    have hCoeff (a : A) (b : D) : (𝟙 M) (ev a b) = q ((𝟙 A) a) (d.hom b) :=
      (kummerScalarPairing_primeCharacterDual K n a b).symm
    have hCup := map_cupOneOne ev evC evE idG (𝟙 A) d.hom (𝟙 M) q hq he hCoeff v y
    dsimp only [idG] at hCup
    rw [ContinuousCohomology.map_id, ContinuousCohomology.map_id] at hCup
    exact congrArg (localKummerTrace K n hn) hCup
  exact (hscalar x).trans ((h _).trans (hscalar x').symm)

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem integralCharacterClass_zsmul {n : ℕ}
    (z : ContinuousH1ZMod (p := n) (G := Absolute)) (m : ℤ) :
    integralCharacterClass (m • z) = m • integralCharacterClass z := by
  let q := (π (Z[n]) 1).hom.toLinearMap.toAddMonoidHom
  change q (characterCrossedHom (m • z)).toCocycle = m • q (characterCrossedHom z).toCocycle
  rw [← map_zsmul q]
  apply congrArg q
  apply cochain_cocycle_injective (Z[n]) 1
  let i := ((homogeneousCochains (Z[n])).iCycles 1).hom.toLinearMap.toAddMonoidHom
  change i (characterCrossedHom (m • z)).toCocycle = i (m • (characterCrossedHom z).toCocycle)
  rw [map_zsmul i]
  change (homogeneousCochains (Z[n])).iCycles 1 (characterCrossedHom (m • z)).toCocycle =
    m • (homogeneousCochains (Z[n])).iCycles 1 (characterCrossedHom z).toCocycle
  rw [CrossedHom.iCycles_toCocycle, CrossedHom.iCycles_toCocycle]
  apply Subtype.ext
  ext a b
  rw [CrossedHom.homogeneous_apply]
  apply ULift.ext
  change (m • z) (Additive.ofMul b) - (m • z) (Additive.ofMul a) =
    m • (z (Additive.ofMul b) - z (Additive.ofMul a))
  rw [character_zsmul_apply K, character_zsmul_apply K]
  exact (smul_sub m _ _).symm

private theorem primeCharacterKummerPairing_zsmul (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (x : continuousCohomology 1 (Z[n])) (y : continuousCohomology 1 Mu[n]) (m : ℤ) :
    primeCharacterKummerPairing K n hn (m • x) y =
      m • primeCharacterKummerPairing K n hn x y := by
  let q := kummerScalarPairing K n
  let hq := kummerScalarPairing_continuous K n
  let he := kummerScalarPairing_equivariant K n
  let f : continuousCohomology 1 (Z[n]) →+ continuousCohomology 2 Mu[n] :=
    { toFun := fun x => cupOneOne q hq he x y
      map_zero' := cupOneOne_zero_left q hq he y
      map_add' := fun x x' => cupOneOne_add_left q hq he x x' y }
  exact map_zsmul ((localKummerTrace K n hn).toAddMonoidHom.comp f) m x

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem kummerH1Conjugation_surjective (τ : K ≃+* K) (j : Ω ≃+* Ω)
    (hj : ∀ k : K, j (algebraMap K Ω k) = algebraMap K Ω (τ k))
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0) :
    Function.Surjective (ContinuousCohomology.map (separableKummerConjugationPullback K τ j hj)
      (separableKummerConjugationCoefficient K τ j hj n) 1) := by
  intro y
  obtain ⟨bar, hbar⟩ := (separableMuH1EquivPowerClasses K n hn).surjective (Multiplicative.ofAdd y)
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective bar
  have hy : separableKummerH1Class K n hn a = y := congrArg Multiplicative.toAdd hbar
  let b := Units.map τ.symm.toMonoidHom a
  refine ⟨separableKummerH1Class K n hn b, ?_⟩
  rw [separableKummerH1Class_conjugation]
  have hab : Units.map τ.toMonoidHom b = a := Units.ext (τ.apply_symm_apply (a : K))
  exact (congrArg (separableKummerH1Class K n hn) hab).trans hy

/-- If conjugating the evaluation element back leaves Kummer evaluation unchanged,
the representing character transforms pointwise by the cyclotomic exponent. -/
theorem character_represents_kummerEvaluation_conjugation (τ : K ≃+* K) (j : Ω ≃+* Ω)
    (hj : ∀ k : K, j (algebraMap K Ω k) = algebraMap K Ω (τ k))
    (hτ : SemilinearValuationCompatible K K τ) (n : ℕ+) [NeZero (n : ℕ)]
    (hn : ((n : ℕ) : K) ≠ 0) {ζ : Ω} (hζ : IsPrimitiveRoot ζ (n : ℕ))
    (β : ZMod (n : ℕ)) (hβ : j ζ = ζ ^ β.val) (a : Absolute)
    (ha : ∀ x : Mu[n], (Mu[n]).ρ a x = x)
    (ha' : ∀ x : Mu[n], (Mu[n]).ρ (separableKummerConjugationPullback K τ j hj a) x = x)
    (z : ContinuousH1ZMod (p := (n : ℕ)) (G := Absolute))
    (hz : ∀ y, primeCharacterKummerPairing K n hn (integralCharacterClass z) y =
      kummerEvaluationFunctional K n hζ a ha y)
    (hEval : ∀ y, kummerEvaluationFunctional K n hζ
      (separableKummerConjugationPullback K τ j hj a) ha' y =
        kummerEvaluationFunctional K n hζ a ha y) (g : Absolute) :
    z (Additive.ofMul (semilinearGaloisConjugateContinuousEquiv τ j hj g)) =
      β * z (Additive.ofMul g) := by
  let r := separableKummerConjugationPullback K τ j hj
  let k := separableKummerConjugationCoefficient K τ j hj n
  let z' := pullbackIntegralCharacter K r z
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective β
  have hEq : z = m • z' := by
    apply integralCharacterClass_inj K
    apply primeCharacterKummerPairing_inj K n hn
    intro y
    obtain ⟨y₀, rfl⟩ := kummerH1Conjugation_surjective K τ j hj n hn y
    have hConj := primeCharacterKummerPairing_conjugation K τ j hj hτ n hn z y₀
    change primeCharacterKummerPairing K n hn (integralCharacterClass z')
      (ContinuousCohomology.map r k 1 y₀) = _ at hConj
    have hE := kummerEvaluationFunctional_conjugation K τ j hj n hζ β hβ a ha ha' y₀
    change kummerEvaluationFunctional K n hζ a ha (ContinuousCohomology.map r k 1 y₀) =
      β * kummerEvaluationFunctional K n hζ (r a) ha' y₀ at hE
    rw [hz, hE, hEval y₀, integralCharacterClass_zsmul K, primeCharacterKummerPairing_zsmul K,
      hConj, hz, zsmul_eq_mul, hm]
  let c := semilinearGaloisConjugateContinuousEquiv τ j hj
  have hValue := DFunLike.congr_fun hEq (Additive.ofMul (c g))
  rw [character_zsmul_apply K] at hValue
  change z (Additive.ofMul (c g)) = m • z (Additive.ofMul (c.symm (c g))) at hValue
  rw [c.symm_apply_apply, zsmul_eq_mul, hm] at hValue
  exact hValue

end JannsenWingberg.Arithmetic
