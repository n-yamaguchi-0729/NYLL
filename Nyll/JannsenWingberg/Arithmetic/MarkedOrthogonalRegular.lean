/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.InitialH1Representation
public import Nyll.JannsenWingberg.Arithmetic.IntegralH1Reduction
public import Nyll.JannsenWingberg.Arithmetic.IntegralH1ReductionAction
public import Nyll.JannsenWingberg.Arithmetic.MarkedEvaluationPerfectCup
public import Mathlib.RepresentationTheory.Subrepresentation
import Nyll.JannsenWingberg.Cohomology.MarkedCupAction
import Nyll.JannsenWingberg.FiniteAlgebra.MarkedPlaneCancellation
import Nyll.JannsenWingberg.FiniteAlgebra.IntegralMarkedPlane
import Nyll.JannsenWingberg.FiniteAlgebra.MarkedProductBilinearForm
import Nyll.JannsenWingberg.FiniteAlgebra.OrthogonalLagrangian
import Nyll.JannsenWingberg.Arithmetic.PadicIntegralH1Reduction
import Nyll.JannsenWingberg.Arithmetic.PadicGaloisIntegralH1Free
import Nyll.JannsenWingberg.Arithmetic.PadicOpenCharacterFiniteness
import Nyll.JannsenWingberg.Arithmetic.CyclotomicActionReduction
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.LinearAlgebra.Prod
import Mathlib.Logic.Function.Basic

/-! # The regular orthogonal complement on the actual arithmetic first module -/

public section

open scoped MonoidAlgebra
open CategoryTheory ClassFieldTower.Cohomology ClassFieldTower.ProP SchemeTheory
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)

namespace JannsenWingberg.Arithmetic

open ArithmeticTame CyclotomicMarking

attribute [local instance] continuousH1ZModModule

universe u v

private theorem sectionConjugationH1_scalarizedCup {E : Type u} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] {T : Type v} [Group T] [TopologicalSpace T]
    (p : ℕ) (π : E →ₜ* T) (s : T →ₜ* E) (hs : π.comp s = ContinuousMonoidHom.id T)
    (J : Subgroup T) [J.Normal] (t : T) (a : ZMod p)
    (tr : continuousCohomologyZModPLifted p (J.comap π.toMonoidHom) 2 ≃+ ZMod p)
    (b : ContinuousH1ZMod (p := p) (G := J.comap π.toMonoidHom) →ₗ[ZMod p]
      ContinuousH1ZMod (p := p) (G := J.comap π.toMonoidHom) →ₗ[ZMod p] ZMod p)
    (hb : ∀ x y, b x y = tr (continuousH1CupProductLifted
      (p := p) (G := J.comap π.toMonoidHom) x y))
    (ν w : ContinuousH1ZMod (p := p) (G := J.comap π.toMonoidHom))
    (hν : sectionConjugationH1 p π s hs J (QuotientGroup.mk' J t) ν = ν)
    (hw : sectionConjugationH1 p π s hs J (QuotientGroup.mk' J t) w = a • w)
    (hων : b w ν = 1) :
    ∀ x y, b (sectionConjugationH1 p π s hs J (QuotientGroup.mk' J t) x)
      (sectionConjugationH1 p π s hs J (QuotientGroup.mk' J t) y) = a * b x y := by
  let Γ := J.comap π.toMonoidHom
  let H := ContinuousH1ZMod (p := p) (G := Γ)
  let ρ := sectionConjugationH1 p π s hs J
  let f : Γ →ₜ* Γ :=
    { toMonoidHom := (MulAut.conjNormal (s t⁻¹)).toMonoidHom
      continuous_toFun :=
        ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _ }
  have hAction (c : H) : continuousH1ZModRestriction (p := p) f c =
      ρ (QuotientGroup.mk' J t) c := by
    apply ContinuousAddMonoidHom.ext
    intro x
    exact (continuousH1ZModRestriction_apply (p := p) f c x).trans
      (sectionConjugationH1_apply p π s hs J t c x.toMul).symm
  have hν' := (hAction ν).trans hν
  have hw' := (hAction w).trans hw
  intro x y
  have h := scalarizedH1Cup_restriction_eq_of_marked p f tr b hb ν w a hν' hw' hων x y
  rw [hAction x, hAction y] at h
  exact h

variable (p : ℕ) [Fact p.Prime]

local notation "Ωp" => SeparableClosure ℚ_[p]
local notation "Gp" => Gal(Ωp/ℚ_[p])
local notation "N" => CommAlgCat.carrier (normalizationCommAlgCat ℤ_[p] Ωp)
local notation "T" => TamePresentation.Carrier p
local notation "k" => ZMod p

local instance (K : Type*) [Field K] : IsTopologicalGroup Gal(SeparableClosure K/K) :=
  inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp K (SeparableClosure K)))

/-- For the actual normalized evaluation character and invariant unramified
coordinate, their orthogonal complement in the marked arithmetic cup is regular. -/
theorem exists_padic_markedRegularOrthogonalComplement (hp2 : p ≠ 2)
    (Q : Ideal N) [Q.IsMaximal] (e : T ≃ₜ* PadicTameQuotient p Q)
    (hDegree : (padicTameDegree p Q).comp (ContinuousMonoidHom.toContinuousMonoidHom e) =
      TamePresentation.degree p)
    (s : T →ₜ* Gp)
    (hs : ((ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp
      (padicTameProjection p Q)).comp s = ContinuousMonoidHom.id T)
    {ζ : Ωp} (hζ : IsPrimitiveRoot ζ (p ^ 2)) (J : OpenNormalSubgroup T)
    (hJ : J.toSubgroup ≤
      ((padicTameModCyclotomicCharacter Q (primitiveRoot_of_primeSquare hζ)).comp
        (ContinuousMonoidHom.toContinuousMonoidHom e)).toMonoidHom.ker)
    (a : J.toSubgroup) :
    let π := (ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp (padicTameProjection p Q)
    let χ := (padicTameModCyclotomicCharacter Q (primitiveRoot_of_primeSquare hζ)).comp
      (ContinuousMonoidHom.toContinuousMonoidHom e)
    let J₀ : Subgroup T := J
    let χJ := QuotientGroup.lift J₀ χ.toMonoidHom hJ
    let Δ := T ⧸ J₀
    let Γ := J₀.comap π.toMonoidHom
    let H := ContinuousH1ZMod (p := p) (G := Γ)
    let aΓ := markedTameSectionRestriction p π s hs J a
    let ρ := sectionConjugationH1 p π s hs J₀
    ∀ (ν : H) (z : ContinuousH1ZMod (p := p ^ 2) (G := Γ)),
      ν (Additive.ofMul aΓ) = 1 →
      (∀ δ, ρ δ ν = ν) →
      IsMarkedPrimeSquareEvaluationCharacter p (markedPreimage π J).toOpenSubgroup aΓ ζ z →
      (∀ (t : T) (x : Γ), z (Additive.ofMul (MulAut.conjNormal (s t) x)) =
        (padicPrimeSquareCyclotomicCharacter hζ (s t) : ZMod (p ^ 2)) * z (Additive.ofMul x)) →
      let w := reduceZModCharacter (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)) z
      ∃ (tr : continuousCohomologyZModPLifted p Γ 2 ≃+ k)
        (b : H ≃ₗ[k] (H →ₗ[k] k)) (S : Subrepresentation ρ),
        (∀ x y, b x y = tr (continuousH1CupProductLifted (p := p) (G := Γ) x y)) ∧
        (∀ x, b x x = 0) ∧ (∀ x, b w x = x (Additive.ofMul aΓ)) ∧
        modPBockstein p w = 0 ∧
        (∀ δ x y, b (ρ δ x) (ρ δ y) = (↑((χJ δ)⁻¹) : k) * b x y) ∧
        S.toSubmodule = (b w).ker ⊓ (b.toLinearMap.flip ν).ker ∧
        Nonempty (S.toRepresentation.Equiv (Representation.leftRegular k Δ)) := by
  intro π χ J₀ χJ Δ Γ H aΓ ρ ν z hνa hν hz hzAct w
  have hp : p.Prime := Fact.out
  let U := (markedPreimage π J).toOpenSubgroup
  have hζp := primitiveRoot_of_primeSquare hζ
  have hFixed (g : U) : (g : Gp) (ζ ^ p) = ζ ^ p := by
    have hg : π (g : Gp) ∈ J₀ := g.2
    have hval := MonoidHom.mem_ker.mp (hJ hg)
    change padicTameModCyclotomicCharacter Q hζp
      (e (e.symm (padicTameProjection p Q g.1))) = 1 at hval
    rw [e.apply_symm_apply, padicTameModCyclotomicCharacter_projection Q hζp] at hval
    rw [padicModCyclotomicCharacter_spec hζp, hval, Units.val_one,
      ZMod.val_one'' hp.ne_one, pow_one]
  have hCup := exists_padic_openMarkedEvaluationPerfectCup p hp2 U aΓ hζ hFixed z hz
  obtain ⟨tr, b, hb, halt, heval, hBock⟩ := hCup
  have hων : b w ν = 1 := (heval ν).trans hνa
  let κ := quotientProj J
  have hκ : Function.Surjective κ := QuotientGroup.mk'_surjective J₀
  let red := ZMod.castHom (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)) k
  have hRed (t : T) : red (padicPrimeSquareCyclotomicCharacter hζ (s t) : ZMod (p ^ 2)) =
      (χJ (κ t) : k) := by
    have ht : padicTameProjection p Q (s t) = e t := by
      apply e.symm.injective
      exact (DFunLike.congr_fun hs t).trans (e.symm_apply_apply t).symm
    have h := congrArg Units.val (padicPrimeSquareCyclotomicCharacter_reduce hζ (s t))
    change red (padicPrimeSquareCyclotomicCharacter hζ (s t) : ZMod (p ^ 2)) =
      (padicModCyclotomicCharacter hζp (s t) : k) at h
    rw [← padicTameModCyclotomicCharacter_projection Q hζp, ht] at h
    exact h
  have hw (δ : Δ) : ρ δ w = (↑((χJ δ)⁻¹) : k) • w := by
    obtain ⟨t, rfl⟩ := hκ δ
    apply ContinuousAddMonoidHom.ext
    intro x
    have h := sectionConjugationH1_apply p π s hs J₀ t w x.toMul
    change (ρ (κ t) w) x = w (Additive.ofMul (MulAut.conjNormal (s t⁻¹) x.toMul)) at h
    apply h.trans
    let ev : H →ₗ[k] k :=
      ({ toFun := fun c : H => c x
         map_zero' := rfl
         map_add' := fun _ _ => rfl } : H →+ k).toZModLinearMap p
    have hsmul : (((↑((χJ (κ t))⁻¹) : k) • w) x) =
        (↑((χJ (κ t))⁻¹) : k) * w x := ev.map_smul _ _
    rw [hsmul]
    change red (z (Additive.ofMul (MulAut.conjNormal (s t⁻¹) x.toMul))) =
      (↑((χJ (κ t))⁻¹) : k) * red (z x)
    rw [hzAct t⁻¹, map_mul, hRed t⁻¹, map_inv κ, map_inv χJ]
    rfl
  have hB (δ : Δ) (x y : H) : b (ρ δ x) (ρ δ y) = (↑((χJ δ)⁻¹) : k) * b x y := by
    obtain ⟨t, rfl⟩ := hκ δ
    exact sectionConjugationH1_scalarizedCup p π s hs J₀ t (↑((χJ (κ t))⁻¹) : k)
      tr b.toLinearMap hb ν w (hν (κ t)) (hw (κ t)) hων x y
  have hModule := exists_padicInitialH1Representation p Q e hDegree s hs hζp J hJ
  obtain ⟨eH, _⟩ := hModule
  let lineInv :=
    ClassFieldTheory.Brauer.scalarCharacterRepresentation ((Units.coeHom k).comp χJ⁻¹)
  let : Finite k[Δ] := Finite.of_injective (fun f : k[Δ] => (f.coeff : Δ → k))
    (fun _ _ h => MonoidAlgebra.coeff_injective (Finsupp.ext (congrFun h)))
  let : Finite H := Finite.of_equiv _ eH.toLinearEquiv.toEquiv.symm
  have hRegular := Representation.exists_regular_orthogonalComplement ρ lineInv
    (fun δ => (χJ δ)⁻¹) (fun _ _ => rfl) eH b.toLinearMap ν w halt hων hν hw hB
  obtain ⟨S, hS, hSreg⟩ := hRegular
  exact ⟨tr, b, S, hb, halt, heval, hBock, hB, hS, hSreg⟩

open LocalFieldTheory
open scoped ValuativeRel

/-- The already selected integral cup and its same marked complement admit a
perfect residual cup on the supplied residual image. The original root trace
supplies the reduction; covariance, the plane formula and perfect restriction
are proved on the supplied charts. -/
private theorem exists_selectedMarkedComplement_reducedPerfectCup (hp2 : p ≠ 2)
    {K : Type u} [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (m : ℕ) (hm : 0 < m)
    {Δ : Type v} [Group Δ]
    (U : OpenSubgroup Gal(SeparableClosure K/K)) (a : U)
    {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ ((p ^ m) ^ 2))
    (hFixed : ∀ g : U, (g : Gal(SeparableClosure K/K)) (ζ ^ (p ^ m)) = ζ ^ (p ^ m))
    (z : ContinuousH1ZMod (p := (p ^ m) ^ 2) (G := U))
    (hz : IsMarkedPrimeSquareEvaluationCharacter (p ^ m) U a ζ z) :
    let _ : IsTopologicalGroup U :=
      inferInstanceAs (IsTopologicalGroup U.toSubgroup)
    let R := ZMod (p ^ m)
    let H := ContinuousH1ZMod (p := p ^ m) (G := U)
    let Hp := ContinuousH1ZMod (p := p) (G := U)
    let hDiv : p ∣ p ^ m := dvd_pow_self p hm.ne'
    let red : R →+* k := ZMod.castHom hDiv k
    let r : H →ₛₗ[red] Hp :=
      { toFun := reduceZModCharacter hDiv
        map_add' := (reduceZModCharacterAddHom hDiv).map_add
        map_smul' := reduceZModCharacter_smul hDiv }
    let w := reduceZModCharacter (dvd_pow_self (p ^ m) (by decide : (2 : ℕ) ≠ 0)) z
    ∀ (tr : continuousCohomologyZModPLifted (p ^ m) U 2 ≃+ R)
      (b : H ≃ₗ[R] Module.Dual R H) (ν : H),
      (∀ x y, b x y = tr (continuousH1CupProductLifted (p := p ^ m) (G := U) x y)) →
      (∀ x, b w x = x (Additive.ofMul a)) → ν (Additive.ofMul a) = 1 →
      ∀ (ρ : Representation R Δ H) (ρp : Representation k Δ Hp) (χJ : Δ →* Rˣ)
        (S : Submodule R H) (Sp : Submodule k Hp)
        (ePlane : ((R × R) × S) ≃ₗ[R] H)
        (eReduced : ((k × k) × Sp) ≃ₗ[k] Hp) (rS : S →ₛₗ[red] Sp),
        (∀ x, ePlane x = x.1.1 • ν + x.1.2 • w + x.2.val) →
        (∀ x y, b (ePlane x) (ePlane y) =
          x.1.2 * y.1.1 - x.1.1 * y.1.2 + b x.2.val y.2.val) →
        (∀ x : S, (rS x : Hp) = r (ePlane ((0, 0), x))) →
        Function.Surjective rS →
        (∀ x : (R × R) × S,
          eReduced ((red x.1.1, red x.1.2), rS x.2) = r (ePlane x)) →
        Function.Surjective r →
        (∀ δ x, r (ρ δ x) = ρp δ (r x)) →
        (∀ δ x y, b (ρ δ x) (ρ δ y) = (↑((χJ δ)⁻¹) : R) * b x y) →
        ∃ (trp : continuousCohomologyZModPLifted p U 2 ≃+ k)
          (bp : Hp ≃ₗ[k] Module.Dual k Hp) (bpS : Sp ≃ₗ[k] Module.Dual k Sp),
          (∀ x y, bp x y = trp (continuousH1CupProductLifted (p := p) (G := U) x y)) ∧
          (∀ x, bp x x = 0) ∧
          (∀ x y : H, red (b x y) = bp (r x) (r y)) ∧
          (∀ δ x y, bp (ρp δ x) (ρp δ y) = red (↑((χJ δ)⁻¹) : R) * bp x y) ∧
          (∀ x y : Sp, bpS x y = bp x.val y.val) ∧
          (∀ x y : S, red (b x.val y.val) = bpS (rS x) (rS y)) ∧
          ∀ x y : (k × k) × Sp, bp (eReduced x) (eReduced y) =
            x.1.2 * y.1.1 - x.1.1 * y.1.2 + bp x.2.val y.2.val := by
  intro instTopologicalGroup R H Hp hDiv red r w tr b ν hCup heval hνa ρ ρp χJ S Sp
    ePlane eReduced rS hChart hForm hValue hSurj hFormula hrSurj hRedAction hB
  have hp : p.Prime := Fact.out
  let nPos : ℕ+ := ⟨p ^ m, pow_pos hp.pos m⟩
  have hm' : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.succ_le_iff.mpr hm)
  have hPower : p ^ m = p ^ (m - 1) * p := by
    rw [← pow_succ, hm']
  let pPos : ℕ+ := ⟨p, hp.pos⟩
  have actualReducedCupSupplier :=
    exists_openMarkedIntegralEvaluationPerfectCup_reduction_of_selected
      (K := K) nPos pPos hDiv (p ^ (m - 1)) hPower
      ((hp.odd_of_ne_two hp2).pow) (hp.odd_of_ne_two hp2)
      U a hζ hFixed z hz tr b.toLinearMap ν hCup heval hνa
  obtain ⟨_, _, _, _, _, reducedCupData⟩ := actualReducedCupSupplier
  extract_lets -descend -merge trEn trnActual hζResidual trEp trp at reducedCupData
  obtain ⟨_, _, bpActual, hCupp, hAltp, hCupReduction, _⟩ := reducedCupData
  let bp : Hp ≃ₗ[k] Module.Dual k Hp := bpActual
  have hCupP : ∀ x y : Hp,
      bp x y = trp (continuousH1CupProductLifted (p := p) (G := U) x y) := hCupp
  have hRedCup (x y : H) : red (b x y) = bp (r x) (r y) := hCupReduction x y
  have hBpAction (δ : Δ) : ∀ x y : Hp,
      bp (ρp δ x) (ρp δ y) = red (↑((χJ δ)⁻¹) : R) * bp x y := by
    refine (Function.Surjective.forall₂ hrSurj
      (p := fun x y : Hp =>
        bp (ρp δ x) (ρp δ y) =
          red (↑((χJ δ)⁻¹) : R) * bp x y)).mpr ?_
    intro x y
    calc
      bp (ρp δ (r x)) (ρp δ (r y)) = bp (r (ρ δ x)) (r (ρ δ y)) :=
        congrArg₂ (fun u v : Hp => bp u v) (hRedAction δ x).symm (hRedAction δ y).symm
      _ = red (b (ρ δ x) (ρ δ y)) := (hRedCup _ _).symm
      _ = red ((↑((χJ δ)⁻¹) : R) * b x y) := congrArg red (hB δ x y)
      _ = red (↑((χJ δ)⁻¹) : R) * bp (r x) (r y) := by
        rw [map_mul, hRedCup]
  have hSubValue (x : S) : (rS x : Hp) = r x.val := by
    have hZero : ePlane ((0, 0), x) = x.val := by
      simpa only [zero_smul, zero_add] using hChart ((0, 0), x)
    exact (hValue x).trans (congrArg r hZero)
  have hSubCup (x y : S) :
      red (b x.val y.val) = bp (rS x : Hp) (rS y : Hp) :=
    (hRedCup x.val y.val).trans
      (congrArg₂ (fun u v : Hp => bp u v) (hSubValue x).symm (hSubValue y).symm)
  have hReducedForm (x y : (R × R) × S) :
      bp (eReduced ((red x.1.1, red x.1.2), rS x.2))
          (eReduced ((red y.1.1, red y.1.2), rS y.2)) =
        red x.1.2 * red y.1.1 - red x.1.1 * red y.1.2 +
          bp (rS x.2 : Hp) (rS y.2 : Hp) := by
    calc
      bp (eReduced ((red x.1.1, red x.1.2), rS x.2))
          (eReduced ((red y.1.1, red y.1.2), rS y.2)) =
          red (b (ePlane x) (ePlane y)) :=
        (congrArg₂ (fun u v : Hp => bp u v) (hFormula x) (hFormula y)).trans
          (hRedCup _ _).symm
      _ = red (x.1.2 * y.1.1 - x.1.1 * y.1.2 + b x.2.val y.2.val) :=
        congrArg red (hForm x y)
      _ = red x.1.2 * red y.1.1 - red x.1.1 * red y.1.2 +
          bp (rS x.2 : Hp) (rS y.2 : Hp) := by
        exact
          (RingHom.map_add (α := R) (β := k) red
            (x.1.2 * y.1.1 - x.1.1 * y.1.2)
            (b x.2.val y.2.val)).trans
            (congrArg₂ (fun s t : k => s + t)
              ((RingHom.map_sub (α := R) (β := k) red
                (x.1.2 * y.1.1) (x.1.1 * y.1.2)).trans
                (congrArg₂ (fun s t : k => s - t)
                  (RingHom.map_mul (α := R) (β := k) red x.1.2 y.1.1)
                  (RingHom.map_mul (α := R) (β := k) red x.1.1 y.1.2)))
              (hSubCup x.2 y.2))
  have hZeroSub (v : Sp) : eReduced ((0, 0), v) = v.val := by
    obtain ⟨x, hx⟩ := hSurj v
    simpa only [map_zero, hx] using
      (hFormula ((0, 0), x)).trans (hValue x).symm
  have hMarkNorm : bp (eReduced ((1, 0), 0)) (eReduced ((0, 1), 0)) = -1 := by
    simpa only [map_zero, map_one, Submodule.coe_zero, zero_mul, mul_one,
      zero_sub, add_zero, LinearMap.zero_apply] using
      hReducedForm ((1, 0), 0) ((0, 1), 0)
  have hMarkSub (c₁ c₂ : R) (v : Sp) :
      bp (eReduced ((red c₁, red c₂), 0)) (eReduced ((0, 0), v)) = 0 := by
    obtain ⟨x, hx⟩ := hSurj v
    simpa only [map_zero, Submodule.coe_zero, mul_zero, sub_zero, add_zero,
      LinearMap.zero_apply, hx] using hReducedForm ((c₁, c₂), 0) ((0, 0), x)
  let eMarked : Hp ≃ₗ[k] (k × k × Sp) :=
    eReduced.symm.trans (LinearEquiv.prodAssoc k k k Sp)
  have hMarkedSymm (c₁ c₂ : k) (v : Sp) :
      eMarked.symm (c₁, c₂, v) = eReduced ((c₁, c₂), v) := rfl
  have hMarkedApply (x : (k × k) × Sp) :
      eMarked (eReduced x) = (x.1.1, x.1.2, x.2) := by
    change (LinearEquiv.prodAssoc k k k Sp) (eReduced.symm (eReduced x)) = _
    exact congrArg (LinearEquiv.prodAssoc k k k Sp)
      (eReduced.symm_apply_apply x)
  have hMarkedSub (v : Sp) : eMarked.symm (0, 0, v) = v.val :=
    (hMarkedSymm 0 0 v).trans (hZeroSub v)
  have hνw : bp (eMarked.symm (1, 0, 0)) (eMarked.symm (0, 1, 0)) = -1 := by
    simpa only [hMarkedSymm] using hMarkNorm
  have hνr (v : Sp) : bp (eMarked.symm (1, 0, 0)) (eMarked.symm (0, 0, v)) = 0 := by
    simpa only [hMarkedSymm, map_one, map_zero] using hMarkSub 1 0 v
  have hwr (v : Sp) : bp (eMarked.symm (0, 1, 0)) (eMarked.symm (0, 0, v)) = 0 := by
    simpa only [hMarkedSymm, map_zero, map_one] using hMarkSub 0 1 v
  have hFormp (x y : (k × k) × Sp) :
      bp (eReduced x) (eReduced y) =
        x.1.2 * y.1.1 - x.1.1 * y.1.2 + bp x.2.val y.2.val := by
    have h := markedProductBilinearForm_eq eMarked bp.toLinearMap hAltp hνw hνr hwr
      (eReduced x) (eReduced y)
    simpa only [hMarkedApply, hMarkedSub, LinearEquiv.coe_toLinearMap bp] using h
  let qPlane : LinearMap.BilinForm k (k × k) :=
    (LinearMap.snd k k k).smulRight (LinearMap.fst k k k) -
      (LinearMap.fst k k k).smulRight (LinearMap.snd k k k)
  let rSp : LinearMap.BilinForm k Sp :=
    LinearMap.BilinForm.restrict bp.toLinearMap Sp
  have actualPerfectSupplier := LinearMap.BilinForm.exists_perfect_rightSummand
    («k» := k) (H := Hp) (V := Sp) (W := k × k)
    bp eReduced qPlane rSp
  have actualPerfectData := actualPerfectSupplier hFormp
  obtain ⟨bpS, hbpS⟩ := actualPerfectData
  have hbpS' (x y : Sp) : bpS x y = bp x.val y.val := hbpS x y
  have hSubReduction (x y : S) :
      red (b x.val y.val) = bpS (rS x) (rS y) :=
    (hSubCup x y).trans (hbpS' (rS x) (rS y)).symm
  exact ⟨trp, bp, bpS, hCupP, hAltp, hRedCup, hBpAction, hbpS', hSubReduction, hFormp⟩

/-- The same integral marked evaluation plane in the original finite p-adic
extension has a regular orthogonal complement of the original base degree.
Its actual coefficient reduction, exact plane chart and original section action
are retained, together with the actual residual image and chart. The integral
and residual regular bases have the same reduced generators. -/
theorem exists_padicFiniteExtensionIntegralMarkedRegularOrthogonalComplement (hp2 : p ≠ 2)
    (K : Type u) [Field K] [aK : Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K)]
    (m : ℕ) (hm : 0 < m) (q : ℕ) (hpq : p ∣ q)
    {T₀ : Type u} [Group T₀] [TopologicalSpace T₀]
    (eT : TamePresentation.Carrier q ≃ₜ* T₀)
    (dT : T₀ →ₜ* ClassFormation.ZHatMul)
    (hDegree : dT.comp (ContinuousMonoidHom.toContinuousMonoidHom eT) =
      TamePresentation.degree q)
    (π : Gal(SeparableClosure K/K) →ₜ* T₀) (s : T₀ →ₜ* Gal(SeparableClosure K/K))
    (hs : π.comp s = ContinuousMonoidHom.id T₀)
    {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ ((p ^ m) ^ 2))
    (hRoot : IsPrimitiveRoot (ζ ^ (p ^ m)) (p ^ m))
    (χ : T₀ →ₜ* (ZMod (p ^ m))ˣ)
    (hχ : ∀ g : Gal(SeparableClosure K/K), χ (π g) = hRoot.autToPow K g)
    (J : OpenNormalSubgroup T₀) (hJ : J.toSubgroup ≤ χ.toMonoidHom.ker)
    (a : J.toSubgroup.comap π.toMonoidHom) :
    let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
    let J₀ : Subgroup T₀ := J
    let χJ := QuotientGroup.lift J₀ χ.toMonoidHom hJ
    let Δ := T₀ ⧸ J₀
    let Γ := J₀.comap π.toMonoidHom
    let R := ZMod (p ^ m)
    let H := ContinuousH1ZMod (p := p ^ m) (G := Γ)
    let n := @Module.finrank ℚ_[p] K _ _ aK.toModule
    let ρ := sectionConjugationH1 (p ^ m) π s hs J₀
    let lineInv : Representation R Δ R :=
      (Algebra.lsmul R R R).toMonoidHom.comp ((Units.coeHom R).comp χJ⁻¹)
    let plane := (Representation.trivial R Δ R).prod lineInv
    ∀ (ν : H) (z : ContinuousH1ZMod (p := (p ^ m) ^ 2) (G := Γ)),
      ν (Additive.ofMul a) = 1 →
      (∀ δ, ρ δ ν = ν) →
      IsMarkedPrimeSquareEvaluationCharacter (p ^ m)
        (markedPreimage π J).toOpenSubgroup a ζ z →
      (∀ (t : T₀) (x : Γ), z (Additive.ofMul (MulAut.conjNormal (s t) x)) =
        (hζ.autToPow K (s t) : ZMod ((p ^ m) ^ 2)) * z (Additive.ofMul x)) →
      let w := reduceZModCharacter (dvd_pow_self (p ^ m) (by decide : (2 : ℕ) ≠ 0)) z
      ∃ (tr : continuousCohomologyZModPLifted (p ^ m) Γ 2 ≃+ R)
        (b : H ≃ₗ[R] (H →ₗ[R] R)) (S : Subrepresentation ρ),
        (∀ x y, b x y = tr (continuousH1CupProductLifted (p := p ^ m) (G := Γ) x y)) ∧
        (∀ x, b x x = 0) ∧ (∀ x, b w x = x (Additive.ofMul a)) ∧
        integralBockstein ⟨p ^ m, pow_pos (Fact.out : p.Prime).pos m⟩ w = 0 ∧
        (∀ δ x y, b (ρ δ x) (ρ δ y) = (↑((χJ δ)⁻¹) : R) * b x y) ∧
        S.toSubmodule = (b w).ker ⊓ (b.toLinearMap.flip ν).ker ∧
        Nonempty (S.toRepresentation.Equiv (Representation.free R Δ (Fin n))) ∧
        ∃ ePlane : (plane.prod S.toRepresentation).Equiv ρ,
          (∀ x, ePlane x = x.1.1 • ν + x.1.2 • w + x.2.val) ∧
          (∀ x y, b (ePlane x) (ePlane y) =
            x.1.2 * y.1.1 - x.1.1 * y.1.2 + b x.2.val y.2.val) ∧
          let hDiv : p ∣ p ^ m := dvd_pow_self p hm.ne'
          let red : R →+* k := ZMod.castHom hDiv k
          let Hp := ContinuousH1ZMod (p := p) (G := Γ)
          let ρp := sectionConjugationH1 p π s hs J₀
          let r : H →ₛₗ[red] Hp :=
            { toFun := reduceZModCharacter hDiv
              map_add' := (reduceZModCharacterAddHom hDiv).map_add
              map_smul' := reduceZModCharacter_smul hDiv }
          ∃ (eFree : (Representation.free R Δ (Fin n)).Equiv S.toRepresentation)
            (τp : Representation k Δ k) (Sp : Subrepresentation ρp)
            (rS : S.toSubmodule →ₛₗ[red] Sp.toSubmodule)
            (eReduced : (((Representation.trivial k Δ k).prod τp).prod
              Sp.toRepresentation).Equiv ρp)
            (eResidual : Sp.toRepresentation.Equiv (Representation.free k Δ (Fin n))),
            (∀ δ c, τp δ c = red (↑((χJ δ)⁻¹) : R) * c) ∧
            (∀ v : Hp, v ∈ Sp.toSubmodule ↔
              ∃ x : S.toSubmodule, r (ePlane ((0, 0), x)) = v) ∧
            (∀ x : S.toSubmodule, (rS x : Hp) = r (ePlane ((0, 0), x))) ∧
            Function.Surjective rS ∧
            (∀ x : S.toSubmodule, rS x = 0 ↔ ∃ y : S.toSubmodule, p • y = x) ∧
            (∀ δ x, rS (S.toRepresentation δ x) = Sp.toRepresentation δ (rS x)) ∧
            (∀ x : (k × k) × Sp.toSubmodule,
              eReduced x = x.1.1 • r (ePlane ((1, 0), 0)) +
                x.1.2 • r (ePlane ((0, 1), 0)) + x.2.val) ∧
            (∀ x : (R × R) × S.toSubmodule,
              eReduced ((red x.1.1, red x.1.2), rS x.2) = r (ePlane x)) ∧
            (∀ i : Fin n, rS (eFree (Finsupp.single i (.single 1 1))) =
              eResidual.symm (Finsupp.single i (.single 1 1))) ∧
            ∃ (trp : continuousCohomologyZModPLifted p Γ 2 ≃+ k)
              (bp : Hp ≃ₗ[k] Module.Dual k Hp)
              (bpS : Sp.toSubmodule ≃ₗ[k] Module.Dual k Sp.toSubmodule),
              (∀ x y, bp x y = trp (continuousH1CupProductLifted (p := p) (G := Γ) x y)) ∧
              (∀ x, bp x x = 0) ∧
              (∀ x y : H, red (b x y) = bp (r x) (r y)) ∧
              (∀ δ x y, bp (ρp δ x) (ρp δ y) = red (↑((χJ δ)⁻¹) : R) * bp x y) ∧
              (∀ x y : Sp.toSubmodule, bpS x y = bp x.val y.val) ∧
              (∀ x y : S.toSubmodule, red (b x.val y.val) = bpS (rS x) (rS y)) ∧
              ∀ x y : (k × k) × Sp.toSubmodule,
                bp (eReduced x) (eReduced y) =
                  x.1.2 * y.1.1 - x.1.1 * y.1.2 + bp x.2.val y.2.val := by
  intro instCharZero J₀ χJ Δ Γ R H n ρ lineInv plane ν z hνa hν hz hzAct w
  have hp : p.Prime := Fact.out
  let : IsTopologicalGroup T₀ :=
    Topology.IsInducing.isTopologicalGroup eT.symm eT.symm.toHomeomorph.isInducing
  let : CompactSpace T₀ := eT.toHomeomorph.compactSpace
  let U := (markedPreimage π J).toOpenSubgroup
  let nPos : ℕ+ := ⟨p ^ m, pow_pos hp.pos m⟩
  have hFixed (g : U) : (g : Gal(SeparableClosure K/K)) (ζ ^ (p ^ m)) = ζ ^ (p ^ m) := by
    have hg : π (g : Gal(SeparableClosure K/K)) ∈ J₀ := g.2
    have hval : hRoot.autToPow K (g : Gal(SeparableClosure K/K)) = 1 :=
      (hχ g).symm.trans (MonoidHom.mem_ker.mp (hJ hg))
    rw [← hRoot.autToPow_spec K (g : Gal(SeparableClosure K/K)), hval, Units.val_one,
      ZMod.val_one'' (Nat.one_lt_pow hm.ne' hp.one_lt).ne', pow_one]
  have actualCupSupplier := exists_openMarkedIntegralEvaluationPerfectCup (K := K) nPos
    (show Odd (p ^ m) from (hp.odd_of_ne_two hp2).pow) U a hζ hFixed z hz
  obtain ⟨_, _, _, _, _, cupData⟩ := actualCupSupplier
  extract_lets -descend -merge trE tr at cupData
  obtain ⟨b, hb, halt, heval, hBock⟩ := cupData
  let b : H ≃ₗ[R] (H →ₗ[R] R) := b
  have hων : b w ν = 1 := (heval ν).trans hνa
  let κ := quotientProj J
  have hκ : Function.Surjective κ := QuotientGroup.mk'_surjective J₀
  let redSquare := ZMod.castHom (dvd_pow_self (p ^ m) (by decide : (2 : ℕ) ≠ 0)) R
  have hRedSquare (t : T₀) : redSquare (hζ.autToPow K (s t) : ZMod ((p ^ m) ^ 2)) =
      (χJ (κ t) : R) := by
    have hRootRed := autToPow_unitsMap_of_dvd
      (dvd_pow_self (p ^ m) (by decide : (2 : ℕ) ≠ 0)) hζ hRoot (s t)
    have hχs : χ t = hRoot.autToPow K (s t) := by
      have h := hχ (s t)
      rw [show π (s t) = t from DFunLike.congr_fun hs t] at h
      exact h
    exact (congrArg Units.val hRootRed).trans (congrArg Units.val hχs).symm
  have hw (δ : Δ) : ρ δ w = (↑((χJ δ)⁻¹) : R) • w := by
    obtain ⟨t, rfl⟩ := hκ δ
    apply ContinuousAddMonoidHom.ext
    intro x
    have h := sectionConjugationH1_apply (p ^ m) π s hs J₀ t w x.toMul
    change (ρ (κ t) w) x = w (Additive.ofMul (MulAut.conjNormal (s t⁻¹) x.toMul)) at h
    apply h.trans
    let ev : H →ₗ[R] R :=
      ({ toFun := fun c : H => c x
         map_zero' := rfl
         map_add' := fun _ _ => rfl } : H →+ R).toZModLinearMap (p ^ m)
    have hsmul : (((↑((χJ (κ t))⁻¹) : R) • w) x) =
        (↑((χJ (κ t))⁻¹) : R) * w x := ev.map_smul _ _
    rw [hsmul]
    change redSquare (z (Additive.ofMul (MulAut.conjNormal (s t⁻¹) x.toMul))) =
      (↑((χJ (κ t))⁻¹) : R) * redSquare (z x)
    rw [hzAct t⁻¹, map_mul, hRedSquare t⁻¹, map_inv κ, map_inv χJ]
    rfl
  have hB (δ : Δ) (x y : H) : b (ρ δ x) (ρ δ y) =
      (↑((χJ δ)⁻¹) : R) * b x y := by
    obtain ⟨t, rfl⟩ := hκ δ
    exact sectionConjugationH1_scalarizedCup (p ^ m) π s hs J₀ t
      (↑((χJ (κ t))⁻¹) : R) tr b.toLinearMap hb ν w (hν (κ t)) (hw (κ t)) hων x y
  let A := (b w).ker ⊓ (b.toLinearMap.flip ν).ker
  have hA (δ : Δ) (x : H) (hx : x ∈ A) : ρ δ x ∈ A := by
    have hl : b w x = 0 := hx.1
    have hm' : b x ν = 0 := hx.2
    have firstSupplier := hB δ w x
    have firstSmul := LinearMap.BilinForm.smul_left (B := b.toLinearMap)
      (↑((χJ δ)⁻¹) : R) w (ρ δ x)
    have firstVector := congrArg (fun y : H => b y (ρ δ x)) (hw δ).symm
    have hl' : (↑((χJ δ)⁻¹) : R) * b w (ρ δ x) = 0 :=
      firstSmul.symm.trans (firstVector.trans
        (firstSupplier.trans
          ((congrArg (fun c : R => (↑((χJ δ)⁻¹) : R) * c) hl).trans
            (mul_zero (↑((χJ δ)⁻¹) : R)))))
    have secondSupplier := hB δ x ν
    have hm'' : b (ρ δ x) ν = 0 :=
      (congrArg (fun y : H => b (ρ δ x) y) (hν δ).symm).trans
        (secondSupplier.trans
          ((congrArg (fun c : R => (↑((χJ δ)⁻¹) : R) * c) hm').trans
            (mul_zero (↑((χJ δ)⁻¹) : R))))
    refine ⟨?_, hm''⟩
    exact ((χJ δ)⁻¹).isUnit.mul_left_cancel (hl'.trans (mul_zero _).symm)
  let S : Subrepresentation ρ := ⟨A, hA⟩
  have actualPlaneSupplier := Representation.exists_integralMarkedPlaneProdEquiv
    ρ lineInv (fun δ => (χJ δ)⁻¹) (fun _ _ => rfl) b.toLinearMap ν w halt hων hν hw S rfl
  obtain ⟨ePlane, hChart, hForm⟩ := actualPlaneSupplier
  have hDiv : p ∣ p ^ m := dvd_pow_self p hm.ne'
  let red : R →+* k := ZMod.castHom hDiv k
  have hm' : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.succ_le_iff.mpr hm)
  have hPower : p ^ m = p ^ (m - 1) * p := by
    rw [← pow_succ, hm']
  have hζp : IsPrimitiveRoot ((ζ ^ (p ^ m)) ^ (p ^ (m - 1))) p :=
    IsPrimitiveRoot.pow (pow_pos hp.pos m) hRoot hPower
  let χp : T₀ →ₜ* kˣ :=
    { toMonoidHom := (ZMod.unitsMap hDiv).comp χ.toMonoidHom
      continuous_toFun :=
        (continuous_of_discreteTopology (f := ZMod.unitsMap hDiv)).comp χ.continuous_toFun }
  have hJp : J₀ ≤ χp.toMonoidHom.ker := by
    intro j hj
    change ZMod.unitsMap hDiv (χ j) = 1
    rw [show χ j = 1 from hJ hj, map_one]
  have hχp (g : Gal(SeparableClosure K/K)) : χp (π g) = hζp.autToPow K g := by
    change ZMod.unitsMap hDiv (χ (π g)) = hζp.autToPow K g
    rw [hχ g]
    exact autToPow_unitsMap_of_dvd hDiv hRoot hζp g
  let χJp := QuotientGroup.lift J₀ χp.toMonoidHom hJp
  let Hp := ContinuousH1ZMod (p := p) (G := Γ)
  let ρp := sectionConjugationH1 p π s hs J₀
  let linep : Representation k Δ k :=
    ClassFieldTheory.Brauer.scalarCharacterRepresentation ((Units.coeHom k).comp χJp⁻¹)
  let planep := (Representation.trivial k Δ k).prod linep
  have actualModpSupplier := exists_padicFiniteExtensionInitialH1Representation
    p K (a := aK) (T₀ := T₀) q hpq eT dT hDegree π s hs hζp χp hχp J hJp
  obtain ⟨eHp, _⟩ := actualModpSupplier
  have actualModpExpected : ρp.Equiv ((Representation.trivial k Δ k).prod
      ((Representation.free k Δ (Fin n)).prod linep)) := eHp
  let perm : ((Representation.trivial k Δ k).prod
      ((Representation.free k Δ (Fin n)).prod linep)).Equiv
      (planep.prod (Representation.free k Δ (Fin n))) :=
    Representation.Equiv.mk
      (((LinearEquiv.refl k k).prodCongr
        (LinearEquiv.prodComm k (Fin n →₀ k[Δ]) k)).trans
        (LinearEquiv.prodAssoc k k k (Fin n →₀ k[Δ])).symm)
      fun δ => LinearMap.ext fun x => rfl
  let r : H →ₛₗ[red] Hp :=
    { toFun := reduceZModCharacter hDiv
      map_add' := (reduceZModCharacterAddHom hDiv).map_add
      map_smul' := reduceZModCharacter_smul hDiv }
  have hReduction := markedPadic_integralH1_reduction p K m hm π s hs J
    χ.toMonoidHom hJ hRoot hχ
  have hRedAction (δ : Δ) (x : H) : r (ρ δ x) = ρp δ (r x) :=
    reduceZModCharacter_sectionConjugation hDiv π s hs J₀ δ x
  have hRedχ (δ : Δ) : red (↑((χJ δ)⁻¹) : R) = (↑((χJp δ)⁻¹) : k) := by
    obtain ⟨t, rfl⟩ := hκ δ
    change (↑(ZMod.unitsMap hDiv ((χ t)⁻¹)) : k) =
      (↑((ZMod.unitsMap hDiv (χ t))⁻¹) : k)
    rw [map_inv]
  have hRedPlane (δ : Δ) (x : R × R) :
      (red (plane δ x).1, red (plane δ x).2) = planep δ (red x.1, red x.2) := by
    apply Prod.ext
    · rfl
    · change red ((↑((χJ δ)⁻¹) : R) * x.2) = (↑((χJp δ)⁻¹) : k) * red x.2
      rw [map_mul, hRedχ]
  have hRootAction (g : Gal(SeparableClosure K/K)) :
      g (ζ ^ (p ^ m)) = (ζ ^ (p ^ m)) ^ (↑(χ (π g)) : R).val :=
    (hRoot.autToPow_spec K g).symm.trans
      (congrArg (fun u : (ZMod (p ^ m))ˣ =>
        (ζ ^ (p ^ m)) ^ (u : ZMod (p ^ m)).val) (hχ g).symm)
  have actualIntegralSupplier := @nonempty_markedPadicIntegralH1Equiv p
    (inferInstance : Fact p.Prime) K (inferInstance : Field K) aK
    (inferInstance : FiniteDimensional ℚ_[p] K) m hm T₀
    (inferInstance : Group T₀) (inferInstance : TopologicalSpace T₀)
    π s hs J χ.toMonoidHom hJ (ζ ^ (p ^ m)) hRoot hRootAction
  obtain ⟨eFree⟩ := actualIntegralSupplier
  have actualIntegralExpected : (Fin (n * Nat.card Δ + 2) → R) ≃ₗ[R] H := eFree
  have hCardSupplier : Nat.card H = Nat.card (Fin (n * Nat.card Δ + 2) → R) :=
    (Nat.card_congr actualIntegralExpected.toEquiv).symm
  have hCard : Nat.card H = (p ^ m) ^ (n * Nat.card Δ + 2) := by
    calc
      Nat.card H = Nat.card (Fin (n * Nat.card Δ + 2) → R) := hCardSupplier
      _ = (p ^ m) ^ (n * Nat.card Δ + 2) := by
        rw [Nat.card_fun, Nat.card_fin]
        change Nat.card (ZMod (p ^ m)) ^ (n * Nat.card Δ + 2) = _
        rw [Nat.card_zmod]
  let : Finite Hp := finite_padicOpenH1 p K U
  have actualLiftingSupplier := Representation.nonempty_primePowerRegularComplement_of_reduction
    p m n hm (G := Δ) (H := H) (M := S.toSubmodule) (V := Hp)
    ρ ρp S.toRepresentation plane planep ePlane r hReduction.1
    (fun x hx => (hReduction.2 x).mp hx) hRedAction hRedPlane
    (actualModpExpected.trans perm) hCard
  obtain ⟨eRegular, Sp, rS, eReduced, eResidual, hImage, hValue, hSurj, hKer,
    hAction, hCoords, hFormula, hGenerators⟩ := actualLiftingSupplier
  have hLinep (δ : Δ) (c : k) : linep δ c = red (↑((χJ δ)⁻¹) : R) * c := by
    change (↑((χJp δ)⁻¹) : k) * c = red (↑((χJ δ)⁻¹) : R) * c
    exact congrArg (fun z : k => z * c) (hRedχ δ).symm
  have hCup : ∀ x y : H,
      b x y = tr (continuousH1CupProductLifted (p := p ^ m) (G := Γ) x y) := hb
  have actualReducedPerfectSupplier :=
    exists_selectedMarkedComplement_reducedPerfectCup p hp2 (K := K) m hm (Δ := Δ)
      U a hζ hFixed z hz tr b ν hCup heval hνa
      ρ ρp χJ S.toSubmodule Sp.toSubmodule
      ePlane.toLinearEquiv eReduced.toLinearEquiv rS hChart hForm hValue hSurj hFormula
      hReduction.1 hRedAction hB
  obtain ⟨trp, bp, bpS, hCupP, hAltp, hRedCup, hBpAction, hbpS', hSubReduction, hFormp⟩ :=
    actualReducedPerfectSupplier
  exact ⟨tr, b, S, hCup, halt, heval, hBock, hB, rfl, ⟨eRegular.symm⟩,
    ePlane, hChart, hForm, eRegular, linep, Sp, rS, eReduced, eResidual,
    hLinep, hImage, hValue, hSurj, hKer, hAction, hCoords, hFormula, hGenerators,
    trp, bp, bpS, hCupP, hAltp, hRedCup, hBpAction, hbpS', hSubReduction, hFormp⟩

end JannsenWingberg.Arithmetic
