/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.MarkedEvaluationCharacter
public import Nyll.JannsenWingberg.Arithmetic.KummerCupEvaluation
public import Nyll.JannsenWingberg.Arithmetic.IntegralKummerCupEvaluation
public import Nyll.JannsenWingberg.Cohomology.ModPBockstein
import Nyll.GaloisCohomology.ProP.PresentationQuotientEquiv

/-! # The marked arithmetic evaluation character under the canonical cup trace -/

public section

open CategoryTheory ClassFieldTower.Cohomology ClassFieldTower.ProP
open ClassFieldTheory.Brauer ContinuousCohomology TopRep
open KummerTheory LocalFieldTheory
open scoped ValuativeRel

namespace JannsenWingberg.Arithmetic

open CyclotomicMarking

noncomputable section

attribute [local instance] separableAbsoluteGalois_locallyCompact
attribute [local instance] continuousH1ZModModule

section LocalField

universe u

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (n : ℕ+)

local instance : NeZero (n : ℕ) := ⟨n.pos.ne'⟩

local notation "Γabs" => Gal(SeparableClosure K/K)
local notation "H" => ContinuousH1ZMod (p := (n : ℕ)) (G := Γabs)
local notation "Mu" => separableMuTopRep K (n : ℕ)

private theorem localEvaluationTrace_of_transferredRoot (hnK : ((n : ℕ) : K) ≠ 0)
    {ζ : K} (hζ : IsPrimitiveRoot ζ (n : ℕ)) {ζ' : SeparableClosure K}
    (hζ' : IsPrimitiveRoot ζ' (n : ℕ)) (hRoot : ζ' = algebraMap K (SeparableClosure K) ζ)
    (a : Γabs) (w : H) (ha : ∀ x : Mu, (Mu).ρ a x = x)
    (hEval : ∀ y : continuousCohomology 1 Mu,
      primeCharacterKummerPairing K n hnK (integralCharacterClass w) y =
        kummerEvaluationFunctional K (n : ℕ) hζ' a ha y) :
    ∀ c : H, integralH2TraceAtPrimitiveRoot K n hnK hζ
      (continuousH1CupProductLifted (p := (n : ℕ)) (G := Γabs) w c) =
        c (Additive.ofMul a) := by
  subst ζ'
  exact integralH2TraceAtPrimitiveRoot_cup_eq_eval_of_kummerEval K n hnK hζ a w ha hEval

end LocalField

section Transport

universe v

variable (p : ℕ) {A B : Type v}
  [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [Group B] [TopologicalSpace B] [IsTopologicalGroup B]

private theorem transportedEvaluationTrace
    (e : A ≃ₜ* B) (tr : continuousCohomologyZModPLifted p A 2 ≃+ ZMod p) (a : B)
    (w : ContinuousH1ZMod (p := p) (G := B))
    (h : ∀ c : ContinuousH1ZMod (p := p) (G := A),
      tr (continuousH1CupProductLifted (p := p) (G := A)
        (continuousH1ZModRestriction (p := p) (ContinuousMonoidHom.toContinuousMonoidHom e) w) c) =
      c (Additive.ofMul (e.symm a))) :
    ∀ c : ContinuousH1ZMod (p := p) (G := B),
      ((continuousCohomologyZModPLiftedLinearEquiv (p := p) e 2).toAddEquiv.trans tr)
        (continuousH1CupProductLifted (p := p) (G := B) w c) = c (Additive.ofMul a) := by
  intro c
  let f : A →ₜ* B := e
  change tr ((continuousCohomologyZModPMapLifted p f 2).hom
    (continuousH1CupProductLifted (p := p) (G := B) w c)) = _
  rw [continuousCohomologyZModPMapLifted_continuousH1Cup, h]
  change c (Additive.ofMul (e (e.symm a))) = c (Additive.ofMul a)
  rw [e.apply_symm_apply]

end Transport

section Integral

universe u

variable {K : Type u} [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (n : ℕ+)

local instance : NeZero (n : ℕ) := ⟨n.pos.ne'⟩

local instance : IsTopologicalGroup Gal(SeparableClosure K/K) :=
  inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp K (SeparableClosure K)))

local instance (U : OpenSubgroup Gal(SeparableClosure K/K)) : IsTopologicalGroup U :=
  inferInstanceAs (IsTopologicalGroup U.toSubgroup)

/-- The reduction of the same marked square-coefficient character is evaluation-dual
for the trace at the original root over the literal finite fixed field. Its cyclic
Bockstein vanishes with the displayed square-coefficient character as a lift. -/
theorem exists_openMarkedIntegralEvaluationTrace
    (U : OpenSubgroup Gal(SeparableClosure K/K)) (a : U)
    {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ ((n : ℕ) ^ 2))
    (hFixed : ∀ g : U, (g : Gal(SeparableClosure K/K)) (ζ ^ (n : ℕ)) = ζ ^ (n : ℕ))
    (z : ContinuousH1ZMod (p := (n : ℕ) ^ 2) (G := U))
    (hz : IsMarkedPrimeSquareEvaluationCharacter (n : ℕ) U a ζ z) :
    let w := reduceZModCharacter (dvd_pow_self (n : ℕ) (by decide : (2 : ℕ) ≠ 0)) z
    let E : IntermediateField K (SeparableClosure K) := IntermediateField.fixedField U.toSubgroup
    ∃ (hFinite : FiniteDimensional K E) (hFix : E.fixingSubgroup = U.toSubgroup),
      let _ : FiniteDimensional K E := hFinite
      let _ : TopologicalSpace E :=
        (finiteExtensionSpectralNormedField K E).toUniformSpace.toTopologicalSpace
      let _ : ValuativeRel E := finiteExtensionSpectralValuativeRel K E
      let _ : IsNonarchimedeanLocalField E := finiteExtensionSpectralIsNonarchimedeanLocalField K E
      let _ : CommSemiring E := (inferInstance : Field E).toSemifield.toCommSemiring
      let _ : Algebra E (SeparableClosure E) := (separableClosure E (AlgebraicClosure E)).algebra
      let A : Gal(SeparableClosure E/E) ≃ₜ* U := fixedFieldAbsoluteEquiv K U E hFix
      ∃ (ζE : E) (hζE : IsPrimitiveRoot ζE (n : ℕ)),
        (ζE : SeparableClosure K) = ζ ^ (n : ℕ) ∧
        let trE : continuousCohomologyZModPLifted (n : ℕ) Gal(SeparableClosure E/E) 2 ≃+
            ZMod (n : ℕ) :=
          integralH2TraceAtPrimitiveRoot E n (Nat.cast_ne_zero.mpr n.pos.ne') hζE
        let tr : continuousCohomologyZModPLifted (n : ℕ) U 2 ≃+ ZMod (n : ℕ) :=
          (continuousCohomologyZModPLiftedLinearEquiv (p := n) A 2).toAddEquiv.trans trE
        (∀ c : ContinuousH1ZMod (p := n) (G := U),
          tr (continuousH1CupProductLifted (p := n) (G := U) w c) = c (Additive.ofMul a)) ∧
        integralBockstein n w = 0 := by
  intro w E
  obtain ⟨hFinite, hFix, data⟩ := hz
  refine ⟨hFinite, hFix, ?_⟩
  intro instFinite instTopology instVal instLocal instCommSemiring instClosureAlgebra A
  obtain ⟨d, _, _, hζ₁, _, ha, _, hZ⟩ := data
  have hζ₀ : IsPrimitiveRoot (ζ ^ (n : ℕ)) (n : ℕ) :=
    IsPrimitiveRoot.pow (pow_pos n.pos 2) hζ (pow_two (n : ℕ))
  obtain ⟨_, _, ζE, hζE, hVal⟩ := openFixedField_finite_contains_primitiveRoot K U hζ₀ hFixed
  refine ⟨ζE, hζE, hVal, ?_⟩
  intro trE tr
  have hRoot : (d ζ) ^ (n : ℕ) = algebraMap E (SeparableClosure E) ζE := by
    rw [← map_pow, ← hVal]
    exact d.commutes ζE
  let f : Gal(SeparableClosure E/E) →ₜ* U := A
  let wE := continuousH1ZModRestriction (p := (n : ℕ)) f w
  have heval := localEvaluationTrace_of_transferredRoot E n
    (Nat.cast_ne_zero.mpr n.pos.ne') hζE hζ₁ hRoot (A.symm a) wE ha hZ
  refine ⟨transportedEvaluationTrace (n : ℕ) A trE a w heval, ?_⟩
  let : LocallyCompactSpace Gal(SeparableClosure K/K) :=
    separableAbsoluteGalois_locallyCompact K
  let : LocallyCompactSpace U := U.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  exact (exists_integralSquare_characterLift_iff_bockstein_eq_zero n w).mp ⟨z, fun _ => rfl⟩

end Integral

variable (p : ℕ) [Fact p.Prime]

private theorem reducePrimeSquareCharacter_bockstein_zero {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (z : ContinuousH1ZMod (p := p ^ 2) (G := G)) :
    modPBockstein p (reduceZModCharacter (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)) z) = 0 :=
  (exists_modPSquare_characterLift_iff_bockstein_eq_zero p _).mp ⟨z, fun _ => rfl⟩

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure ℚ_[p]
local notation "Gp" => Gal(Ωp/Kp)

local instance : IsTopologicalGroup Gp :=
  inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp Kp Ωp))

local instance (U : OpenSubgroup Gp) : IsTopologicalGroup U :=
  inferInstanceAs (IsTopologicalGroup U.toSubgroup)

/-- The marked prime-square character reduces to the evaluation-dual line for the
canonical fixed-field cup trace. The reduced character has zero ordinary Bockstein. -/
theorem exists_padic_openMarkedEvaluationTrace (U : OpenSubgroup Gp) (a : U)
    {ζ : Ωp} (hζ : IsPrimitiveRoot ζ (p ^ 2)) (hFixed : ∀ g : U, (g : Gp) (ζ ^ p) = ζ ^ p)
    (z : ContinuousH1ZMod (p := p ^ 2) (G := U))
    (hz : IsMarkedPrimeSquareEvaluationCharacter p U a ζ z) :
    let w := reduceZModCharacter (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)) z
    ∃ tr : continuousCohomologyZModPLifted p U 2 ≃+ ZMod p,
      (∀ c : ContinuousH1ZMod (p := p) (G := U),
        tr (continuousH1CupProductLifted (p := p) (G := U) w c) = c (Additive.ofMul a)) ∧
      modPBockstein p w = 0 := by
  intro w
  have hp : p.Prime := Fact.out
  obtain ⟨_, _, _, _, _, hEval, _⟩ :=
    exists_openMarkedIntegralEvaluationTrace (K := Kp) ⟨p, hp.pos⟩ U a hζ hFixed z hz
  refine ⟨_, hEval, ?_⟩
  let : LocallyCompactSpace Gp :=
    inferInstanceAs (LocallyCompactSpace (InfiniteGalois.profiniteGalGrp Kp Ωp))
  let : LocallyCompactSpace U := U.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  exact reducePrimeSquareCharacter_bockstein_zero p (G := U) z

end

end JannsenWingberg.Arithmetic
