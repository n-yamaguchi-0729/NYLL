/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.MarkedOrthogonalRegular
public import Nyll.JannsenWingberg.Arithmetic.MarkedKummerInterval
import Nyll.JannsenWingberg.Arithmetic.MarkedKummerPowerClass
import Nyll.JannsenWingberg.Arithmetic.OpenLocalTateCoefficients
public import Nyll.JannsenWingberg.Cohomology.ModPBocksteinNaturality
import Nyll.JannsenWingberg.Arithmetic.ArithmeticBockstein
import Nyll.JannsenWingberg.Arithmetic.MarkedCharacterActions
import Nyll.JannsenWingberg.Arithmetic.CyclotomicActionReduction
import Nyll.JannsenWingberg.FiniteAlgebra.MarkedFunctionalRestriction
import Nyll.JannsenWingberg.FiniteAlgebra.OrthogonalLagrangian
import Nyll.JannsenWingberg.Cohomology.SectionBocksteinAction
import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.LocalTatePairing
import Nyll.JannsenWingberg.Cohomology.UnramifiedBockstein
import Nyll.JannsenWingberg.Arithmetic.ModelMarkedCupForm
import Nyll.JannsenWingberg.Cohomology.ModelMarkedH1Representation
import Nyll.JannsenWingberg.Cohomology.ModelMarkedBocksteinCoordinates
import Nyll.JannsenWingberg.Cohomology.ModelRegularHyperbolicIsometry
import Nyll.JannsenWingberg.FiniteAlgebra.MarkedHyperbolicComparison
import Nyll.JannsenWingberg.FiniteAlgebra.MarkedPlaneComparison
import Nyll.JannsenWingberg.FiniteAlgebra.PrimePowerRegularLifting
import Nyll.JannsenWingberg.Tame.TameCyclotomicHomCount
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.RepresentationTheory.Intertwining
import Batteries.Logic

/-! # The nonzero Bockstein functional on the arithmetic regular summand -/

public section

open ClassFieldTower.Cohomology ClassFieldTower.ProP ClassFormation SchemeTheory

namespace JannsenWingberg.Arithmetic

open ArithmeticTame CyclotomicMarking

attribute [local instance] continuousH1ZModModule

section Integral

universe u

variable {K : Type u} [Field K] (n : ℕ+)

local instance : NeZero (n : ℕ) := ⟨n.pos.ne'⟩

local instance markedRegularBocksteinAbsoluteIsTopologicalGroup :
    IsTopologicalGroup Gal(SeparableClosure K/K) :=
  inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp K (SeparableClosure K)))

local instance markedRegularBocksteinOpenIsTopologicalGroup
    (U : OpenSubgroup Gal(SeparableClosure K/K)) : IsTopologicalGroup U :=
  inferInstanceAs (IsTopologicalGroup U.toSubgroup)

/-- The supplied cyclotomic Bockstein character belongs to the same marked
orthogonal complement. Its original value `-1` at the supplied element gives
the explicit primitive functional, minus evaluation there, on that complement.
The pairing, trace, characters and integral degree are all retained. -/
theorem markedIntegralBocksteinCharacter_mem_complement
    (U : OpenSubgroup Gal(SeparableClosure K/K))
    {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ ((n : ℕ) ^ 2))
    (a g : U) (d : Additive U →ₜ+ ZHat)
    (tr : continuousCohomologyZModPLifted (n : ℕ) U 2 ≃+ ZMod (n : ℕ))
    (b : ContinuousH1ZMod (p := n) (G := U) ≃ₗ[ZMod (n : ℕ)]
      Module.Dual (ZMod (n : ℕ)) (ContinuousH1ZMod (p := n) (G := U)))
    (w θ : ContinuousH1ZMod (p := n) (G := U))
    (hCup : ∀ x y, b x y = tr (continuousH1CupProductLifted (p := n) (G := U) x y))
    (hEval : ∀ c, b w c = c (Additive.ofMul a))
    (hθ : ∀ x : U, (hζ.autToPow K x.val : ZMod ((n : ℕ) ^ 2)) =
      1 + integralSquareInclusion n (θ (Additive.ofMul x)))
    (hBock : ∀ c : ContinuousH1ZMod (p := n) (G := U),
      integralBockstein n c = -continuousH1CupProductLifted (p := n) (G := U) θ c)
    (ha : hζ.autToPow K a.val = 1) (hg : θ (Additive.ofMul g) = -1)
    (S : Submodule (ZMod (n : ℕ)) (ContinuousH1ZMod (p := n) (G := U))) :
    let ν := (zHatReduction (n : ℕ) n.pos).comp d
    S = (b w).ker ⊓ (b.toLinearMap.flip ν).ker →
      ∃ hθS : θ ∈ S, ∃ f : Module.Dual (ZMod (n : ℕ)) S,
        (∀ x : S, f x = -x.val (Additive.ofMul g)) ∧ f ⟨θ, hθS⟩ = 1 := by
  intro ν hS
  let : LocallyCompactSpace Gal(SeparableClosure K/K) :=
    ClassFieldTheory.Brauer.separableAbsoluteGalois_locallyCompact K
  let : LocallyCompactSpace U := U.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have hθa : θ (Additive.ofMul a) = 0 := by
    apply integralSquareInclusion_injective n
    have h := hθ a
    rw [ha, Units.val_one] at h
    have hZero : integralSquareInclusion n (θ (Additive.ofMul a)) = 0 :=
      add_left_cancel (h.symm.trans (add_zero 1).symm)
    exact hZero.trans (map_zero (integralSquareInclusion n)).symm
  have hνB : integralBockstein n ν = 0 := integralBockstein_zHatReduction_eq_zero n d
  have hCupν : continuousH1CupProductLifted (p := n) (G := U) θ ν = 0 := by
    have h := hBock ν
    rw [hνB] at h
    exact neg_eq_zero.mp h.symm
  have hθS : θ ∈ S := by
    rw [hS]
    constructor
    · exact (hEval θ).trans hθa
    · exact (hCup θ ν).trans ((congrArg tr hCupν).trans (map_zero tr))
  let H := ContinuousH1ZMod (p := n) (G := U)
  let ev : H →ₗ[ZMod (n : ℕ)] ZMod (n : ℕ) :=
    ({ toFun := fun c : H => c (Additive.ofMul g)
       map_zero' := rfl
       map_add' := fun _ _ => rfl } : H →+ ZMod (n : ℕ)).toZModLinearMap (n : ℕ)
  refine ⟨hθS, -(ev.comp S.subtype), fun _ => rfl, ?_⟩
  change -θ (Additive.ofMul g) = 1
  rw [hg, neg_neg]

end Integral

variable (p : ℕ) [Fact p.Prime]

attribute [local instance] markedRegularBocksteinAbsoluteIsTopologicalGroup
  markedRegularBocksteinOpenIsTopologicalGroup

local notation "Ωp" => SeparableClosure ℚ_[p]
local notation "Gp" => Gal(Ωp/ℚ_[p])
local notation "N" => CommAlgCat.carrier (normalizationCommAlgCat ℤ_[p] Ωp)
local notation "T" => TamePresentation.Carrier p
local notation "k" => ZMod p

local instance : IsTopologicalGroup Gp :=
  inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp ℚ_[p] Ωp))

/-- With the integral unramified degree and the marked prime-square evaluation
character, the arithmetic Bockstein vanishes on the marked plane and gives a
nonzero functional on the regular complement. It transforms by the cup character. -/
theorem exists_padic_markedRegularBockstein (hp2 : p ≠ 2)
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
    ∀ (d : Γ →ₜ* ZHatMul) (z : ContinuousH1ZMod (p := p ^ 2) (G := Γ)),
      d aΓ = Multiplicative.ofAdd (1 : ZHat) →
      (∀ (g : Gp) (x : Γ), d (MulAut.conjNormal g x) = d x) →
      IsMarkedPrimeSquareEvaluationCharacter p (markedPreimage π J).toOpenSubgroup aΓ ζ z →
      (∀ (t : T) (x : Γ), z (Additive.ofMul (MulAut.conjNormal (s t) x)) =
        (padicPrimeSquareCyclotomicCharacter hζ (s t) : ZMod (p ^ 2)) * z (Additive.ofMul x)) →
      let ν : H := (zHatReduction p (Fact.out : p.Prime).pos).comp
        ⟨d.toMonoidHom.toAdditive, d.continuous_toFun⟩
      let w := reduceZModCharacter (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)) z
      ∃ (tr : continuousCohomologyZModPLifted p Γ 2 ≃+ k)
        (b : H ≃ₗ[k] Module.Dual k H) (S : Subrepresentation ρ)
        (β : Module.Dual k S.toSubmodule),
        (∀ x y, b x y = tr (continuousH1CupProductLifted (p := p) (G := Γ) x y)) ∧
        (∀ x, b x x = 0) ∧ (∀ x, b w x = x (Additive.ofMul aΓ)) ∧
        (∀ δ x y, b (ρ δ x) (ρ δ y) = (↑((χJ δ)⁻¹) : k) * b x y) ∧
        S.toSubmodule = (b w).ker ⊓ (b.toLinearMap.flip ν).ker ∧
        Nonempty (S.toRepresentation.Equiv (Representation.leftRegular k Δ)) ∧
        modPBockstein p ν = 0 ∧ modPBockstein p w = 0 ∧ β ≠ 0 ∧
        (∀ δ x, β (S.toRepresentation δ x) = (↑((χJ δ)⁻¹) : k) * β x) ∧
        ∀ (u v : k) (x : S.toSubmodule), tr (modPBockstein p (u • ν + v • w + x.val)) = β x := by
  intro π χ J₀ χJ Δ Γ H aΓ ρ d z hd hdinv hz hzAct ν w
  let U := (markedPreimage π J).toOpenSubgroup
  let : LocallyCompactSpace Gp :=
    ClassFieldTheory.Brauer.separableAbsoluteGalois_locallyCompact ℚ_[p]
  let : LocallyCompactSpace Γ := U.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let d₀ : Additive Γ →ₜ+ ZHat := ⟨d.toMonoidHom.toAdditive, d.continuous_toFun⟩
  let red := zHatReduction p (Fact.out : p.Prime).pos
  have hνa : ν (Additive.ofMul aΓ) = 1 := by
    change red (d aΓ).toAdd = 1
    rw [hd]
    exact zHatReduction_one _ _
  have hν (δ : Δ) : ρ δ ν = ν :=
    sectionH1_zHatReduction_invariant p π s hs J₀ d (fun t x => hdinv (s t) x) δ
  have hνB : modPBockstein p ν = 0 := modPBockstein_zHatReduction_eq_zero p d₀
  have hRegular :=
    exists_padic_markedRegularOrthogonalComplement p hp2 Q e hDegree s hs hζ J hJ a
      ν z hνa hν hz hzAct
  obtain ⟨tr, b, S, hb, halt, heval, hwB, hCov, hS, hReg⟩ := hRegular
  let B : H →ₗ[k] k :=
    ({ toFun := fun x : H => tr (modPBockstein p x)
       map_zero' := (congrArg tr (modPBockstein_zero (G := Γ) p)).trans (map_zero tr)
       map_add' := fun x y => (congrArg tr (modPBockstein_add p x y)).trans
         (map_add tr _ _) } : H →+ k).toZModLinearMap p
  let β : Module.Dual k S.toSubmodule := B.comp S.toSubmodule.subtype
  have hν₀ : B ν = 0 := (congrArg tr hνB).trans (map_zero tr)
  have hw₀ : B w = 0 := (congrArg tr hwB).trans (map_zero tr)
  have hTrace (u v : k) (x : S.toSubmodule) : B (u • ν + v • w + x.val) = β x :=
    ProCGroups.FiniteAlgebra.linearMap_markedPlane_sum B ν w hν₀ hw₀ u v x.val
  have hOne : b w ν = 1 := (heval ν).trans hνa
  have hBne : B ≠ 0 := by
    intro hn
    have hPrimitive := exists_padic_markedPrimitiveBockstein (p := p) hp2 Q e hζ J hJ
    obtain ⟨_, _, _, _, _, _, _, _, hSurj⟩ := hPrimitive
    obtain ⟨x, hx⟩ := hSurj (tr.symm 1)
    have hzero : B x = 0 := congrArg (fun f : H →ₗ[k] k => f x) hn
    have hx₀ : B x = 1 := (congrArg tr hx).trans (tr.apply_symm_apply 1)
    exact one_ne_zero (hx₀.symm.trans hzero)
  have hβ : β ≠ 0 :=
    ProCGroups.FiniteAlgebra.linearMap_orthogonalComplement_ne_zero b.toLinearMap ν w
      halt hOne S.toSubmodule hS B hν₀ hw₀ hBne
  have hBCov := sectionH1_scalarizedBockstein_covariant p π s hs J₀
    (fun δ => (↑((χJ δ)⁻¹) : k)) tr b.toLinearMap hb ν w hOne hCov
  refine ⟨tr, b, S, β, hb, halt, heval, hCov, hS, hReg, hνB, hwB, hβ, ?_, hTrace⟩
  intro δ x
  exact hBCov δ x.val

open LocalFieldTheory
open scoped ValuativeRel

universe v

/-- On the original finite p-adic extension, the same square-root character,
integral degree and marked evaluation character give a primitive cyclotomic
vector in the same regular orthogonal complement. The Bockstein is represented
by this vector under the restricted perfect cup form and is surjective there.
Its value-one witness is obtained from minus evaluation at the supplied wild
orientation element, without replacing the trace, pairing or plane chart. -/
theorem exists_padicFiniteExtensionIntegralMarkedRegularBockstein (hp2 : p ≠ 2)
    (K : Type v) [Field K] [aK : Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K)]
    (m : ℕ) (hm : 0 < m) (q : ℕ) (hpq : p ∣ q)
    {T₀ : Type v} [Group T₀] [TopologicalSpace T₀]
    (eT : TamePresentation.Carrier q ≃ₜ* T₀)
    (dT : T₀ →ₜ* ZHatMul)
    (hDegree : dT.comp (ContinuousMonoidHom.toContinuousMonoidHom eT) =
      TamePresentation.degree q)
    (π : Gal(SeparableClosure K/K) →ₜ* T₀) (s : T₀ →ₜ* Gal(SeparableClosure K/K))
    (hs : π.comp s = ContinuousMonoidHom.id T₀)
    {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ ((p ^ m) ^ 2))
    (hRoot : IsPrimitiveRoot (ζ ^ (p ^ m)) (p ^ m))
    (χ : T₀ →ₜ* (ZMod (p ^ m))ˣ)
    (hχ : ∀ g : Gal(SeparableClosure K/K), χ (π g) = hRoot.autToPow K g)
    (J : OpenNormalSubgroup T₀) (hJ : J.toSubgroup ≤ χ.toMonoidHom.ker)
    (a g : J.toSubgroup.comap π.toMonoidHom)
    (ha : hζ.autToPow K a.val = 1)
    (hg : (hζ.autToPow K g.val : ZMod ((p ^ m) ^ 2)) =
      1 - ((p ^ m : ℕ) : ZMod ((p ^ m) ^ 2))) :
    let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
    let nPos : ℕ+ := ⟨p ^ m, pow_pos (Fact.out : p.Prime).pos m⟩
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
    ∀ (d : Γ →ₜ* ZHatMul) (z : ContinuousH1ZMod (p := (p ^ m) ^ 2) (G := Γ)),
      d a = Multiplicative.ofAdd (1 : ZHat) →
      (∀ (σ : Gal(SeparableClosure K/K)) (x : Γ), d (MulAut.conjNormal σ x) = d x) →
      IsMarkedPrimeSquareEvaluationCharacter (p ^ m)
        (markedPreimage π J).toOpenSubgroup a ζ z →
      (∀ (t : T₀) (x : Γ), z (Additive.ofMul (MulAut.conjNormal (s t) x)) =
        (hζ.autToPow K (s t) : ZMod ((p ^ m) ^ 2)) * z (Additive.ofMul x)) →
      let ν : H := (zHatReduction (p ^ m) nPos.pos).comp
        ⟨d.toMonoidHom.toAdditive, d.continuous_toFun⟩
      let w := reduceZModCharacter (dvd_pow_self (p ^ m) (by decide : (2 : ℕ) ≠ 0)) z
      ∃ (tr : continuousCohomologyZModPLifted (p ^ m) Γ 2 ≃+ R)
        (b : H ≃ₗ[R] Module.Dual R H) (S : Subrepresentation ρ) (θ : H)
        (bS : S.toSubmodule ≃ₗ[R] Module.Dual R S.toSubmodule)
        (β : Module.Dual R S.toSubmodule),
        (∀ x y, b x y = tr (continuousH1CupProductLifted (p := p ^ m) (G := Γ) x y)) ∧
        (∀ x, b x x = 0) ∧ (∀ x, b w x = x (Additive.ofMul a)) ∧
        (∀ δ x y, b (ρ δ x) (ρ δ y) = (↑((χJ δ)⁻¹) : R) * b x y) ∧
        S.toSubmodule = (b w).ker ⊓ (b.toLinearMap.flip ν).ker ∧
        Nonempty (S.toRepresentation.Equiv (Representation.free R Δ (Fin n))) ∧
        (∀ x : Γ, (hζ.autToPow K x.val : ZMod ((p ^ m) ^ 2)) =
          (1 : ZMod ((nPos : ℕ) ^ 2)) + integralSquareInclusion nPos (θ (Additive.ofMul x))) ∧
        (∀ x : H, integralBockstein nPos x =
          -continuousH1CupProductLifted (p := p ^ m) (G := Γ) θ x) ∧
        (∀ (σ : Gal(SeparableClosure K/K)) (x : Γ)
          (hConj : σ * x.val * σ⁻¹ ∈ Γ),
          θ (Additive.ofMul ⟨σ * x.val * σ⁻¹, hConj⟩) = θ (Additive.ofMul x)) ∧
        (∀ δ, ρ δ θ = θ) ∧ θ (Additive.ofMul g) = -1 ∧
        (∀ x y : S.toSubmodule, bS x y = b x.val y.val) ∧
        integralBockstein nPos ν = 0 ∧ integralBockstein nPos w = 0 ∧
        (∀ x : S.toSubmodule, β x = -b θ x.val) ∧
        (∀ δ x, β (S.toRepresentation δ x) = (↑((χJ δ)⁻¹) : R) * β x) ∧
        Function.Surjective β ∧
        (∀ (u v : R) (x : S.toSubmodule),
          tr (integralBockstein nPos (u • ν + v • w + x.val)) = β x) ∧
        (∃ hθS : θ ∈ S.toSubmodule, ∃ f : Module.Dual R S.toSubmodule,
          (∀ x : S.toSubmodule, f x = -x.val (Additive.ofMul g)) ∧
          f ⟨θ, hθS⟩ = 1 ∧ β (bS.symm f) = 1) ∧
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
  intro instCharZero nPos J₀ χJ Δ Γ R H n ρ lineInv plane d z hd hdinv hz hzAct ν w
  have hp : p.Prime := Fact.out
  let U := (markedPreimage π J).toOpenSubgroup
  let : LocallyCompactSpace Gal(SeparableClosure K/K) :=
    ClassFieldTheory.Brauer.separableAbsoluteGalois_locallyCompact K
  let : LocallyCompactSpace Γ := U.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let d₀ : Additive Γ →ₜ+ ZHat := ⟨d.toMonoidHom.toAdditive, d.continuous_toFun⟩
  have hνa : ν (Additive.ofMul a) = 1 := by
    change zHatReduction (p ^ m) nPos.pos (d a).toAdd = 1
    rw [hd]
    exact zHatReduction_one _ _
  have hν (δ : Δ) : ρ δ ν = ν :=
    sectionH1_zHatReduction_invariant_of_pos (p ^ m) π s hs J₀ nPos.pos d
      (fun t x => hdinv (s t) x) δ
  have hνB : integralBockstein nPos ν = 0 := integralBockstein_zHatReduction_eq_zero nPos d₀
  have actualComplementSupplier :=
    @exists_padicFiniteExtensionIntegralMarkedRegularOrthogonalComplement p
      (inferInstance : Fact p.Prime) hp2 K (inferInstance : Field K) aK
      (inferInstance : FiniteDimensional ℚ_[p] K) (inferInstance : ValuativeRel K)
      (inferInstance : TopologicalSpace K) (inferInstance : IsNonarchimedeanLocalField K)
      (inferInstance : Valuation.HasExtension
        (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K))
      m hm q hpq T₀ (inferInstance : Group T₀) (inferInstance : TopologicalSpace T₀)
      eT dT hDegree π s hs ζ hζ hRoot χ hχ J hJ a ν z hνa hν hz hzAct
  obtain ⟨tr, b, S, hCup, hAlt, hEval, hwB, hCov, hS, hReg,
    ePlane, hChart, hForm, hResidual⟩ := actualComplementSupplier
  have hFixed (x : U) : (x : Gal(SeparableClosure K/K)) (ζ ^ (p ^ m)) = ζ ^ (p ^ m) := by
    have hx : π (x : Gal(SeparableClosure K/K)) ∈ J₀ := x.2
    have hval : hRoot.autToPow K (x : Gal(SeparableClosure K/K)) = 1 :=
      (hχ x).symm.trans (MonoidHom.mem_ker.mp (hJ hx))
    rw [← hRoot.autToPow_spec K (x : Gal(SeparableClosure K/K)), hval, Units.val_one,
      ZMod.val_one'' (Nat.one_lt_pow hm.ne' hp.one_lt).ne', pow_one]
  have actualRootSupplier := @exists_openIntegralRootBocksteinCharacter p
    (inferInstance : Fact p.Prime) K (inferInstance : Field K) instCharZero m hm U ζ hζ hFixed
  have actualRootExpected : ∃ θ : H,
      (∀ x : Γ, (hζ.autToPow K x.val : ZMod ((p ^ m) ^ 2)) =
        (1 : ZMod ((nPos : ℕ) ^ 2)) + integralSquareInclusion nPos (θ (Additive.ofMul x))) ∧
      (∀ x : H, integralBockstein (G := Γ) nPos x =
        -continuousH1CupProductLifted (p := p ^ m) (G := Γ) θ x) ∧
      (∀ (σ : Gal(SeparableClosure K/K)) (x : Γ)
        (hConj : σ * x.val * σ⁻¹ ∈ Γ),
        θ (Additive.ofMul ⟨σ * x.val * σ⁻¹, hConj⟩) = θ (Additive.ofMul x)) ∧
      ∀ x : Γ, (hζ.autToPow K x.val : ZMod ((p ^ m) ^ 2)) =
        1 - ((p ^ m : ℕ) : ZMod ((p ^ m) ^ 2)) → θ (Additive.ofMul x) = -1 :=
    actualRootSupplier
  obtain ⟨θ, hθ, hBock, hInvariant, hOrientation⟩ := actualRootExpected
  have hθg : θ (Additive.ofMul g) = -1 := hOrientation g hg
  have hθAction (δ : Δ) : ρ δ θ = θ := by
    obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective J₀ δ
    apply ContinuousAddMonoidHom.ext
    intro x
    apply (sectionConjugationH1_apply (p ^ m) π s hs J₀ t θ x.toMul).trans
    exact hInvariant (s t⁻¹) x.toMul (MulAut.conjNormal (s t⁻¹) x.toMul).property
  have actualMembershipSupplier := @markedIntegralBocksteinCharacter_mem_complement K
    (inferInstance : Field K) nPos U ζ hζ a g d₀ tr b w θ hCup hEval hθ hBock ha hθg
    S.toSubmodule hS
  have actualMembershipExpected :
      ∃ hθS : θ ∈ S.toSubmodule, ∃ f : Module.Dual R S.toSubmodule,
        (∀ x : S.toSubmodule, f x = -x.val (Additive.ofMul g)) ∧ f ⟨θ, hθS⟩ = 1 :=
    actualMembershipSupplier
  obtain ⟨hθS, f, hf, hfθ⟩ := actualMembershipExpected
  let qPlane : LinearMap.BilinForm R (R × R) :=
    (LinearMap.snd R R R).smulRight (LinearMap.fst R R R) -
      (LinearMap.fst R R R).smulRight (LinearMap.snd R R R)
  let rS : LinearMap.BilinForm R S.toSubmodule :=
    LinearMap.BilinForm.restrict b.toLinearMap S.toSubmodule
  have actualPerfectSupplier := LinearMap.BilinForm.exists_perfect_rightSummand
    («k» := R) (H := H) (V := S.toSubmodule) (W := R × R)
    b ePlane.toLinearEquiv qPlane rS
  have actualPerfectResult := actualPerfectSupplier hForm
  obtain ⟨bS, hbS⟩ := actualPerfectResult
  have hbS' (x y : S.toSubmodule) : bS x y = b x.val y.val := hbS x y
  let B : H →ₗ[R] R := -b θ
  let β : Module.Dual R S.toSubmodule := B.comp S.toSubmodule.subtype
  have hBTrace (x : H) : B x = tr (integralBockstein nPos x) := by
    change -(b θ x) = tr (integralBockstein nPos x)
    exact (congrArg Neg.neg (hCup θ x)).trans
      ((map_neg tr _).symm.trans (congrArg tr (hBock x)).symm)
  have hBν : B ν = 0 := (hBTrace ν).trans ((congrArg tr hνB).trans (map_zero tr))
  have hBw : B w = 0 := (hBTrace w).trans ((congrArg tr hwB).trans (map_zero tr))
  have hβCov (δ : Δ) (x : S.toSubmodule) :
      β (S.toRepresentation δ x) = (↑((χJ δ)⁻¹) : R) * β x := by
    change -b θ (ρ δ x.val) = (↑((χJ δ)⁻¹) : R) * -b θ x.val
    have hLeft : b (ρ δ θ) (ρ δ x.val) = b θ (ρ δ x.val) :=
      congrArg (fun y : H => b y (ρ δ x.val)) (hθAction δ)
    have hValue : b θ (ρ δ x.val) = (↑((χJ δ)⁻¹) : R) * b θ x.val :=
      hLeft.symm.trans (hCov δ θ x.val)
    exact (congrArg Neg.neg hValue).trans (mul_neg _ _).symm
  let θS : S.toSubmodule := ⟨θ, hθS⟩
  let y := bS.symm f
  have hy : bS y θS = 1 :=
    (congrArg (fun ℓ : Module.Dual R S.toSubmodule => ℓ θS)
      (bS.apply_symm_apply f)).trans hfθ
  have hβy : β y = 1 := by
    change -(b θ y.val) = 1
    have hAlt' : b.toLinearMap.IsAlt := hAlt
    exact (LinearMap.BilinForm.IsAlt.neg_eq hAlt' θ y.val).trans
      ((hbS' y θS).symm.trans hy)
  have hβSurj : Function.Surjective β := by
    intro c
    refine ⟨c • y, ?_⟩
    rw [map_smul, hβy, smul_eq_mul, mul_one]
  have hTrace (u v : R) (x : S.toSubmodule) :
      tr (integralBockstein nPos (u • ν + v • w + x.val)) = β x :=
    (hBTrace _).symm.trans
      (ProCGroups.FiniteAlgebra.linearMap_markedPlane_sum B ν w hBν hBw u v x.val)
  refine ⟨tr, b, S, θ, bS, β, hCup, hAlt, hEval, hCov, hS, hReg, hθ, hBock,
    hInvariant, hθAction, hθg, hbS', hνB, hwB, fun _ => rfl, hβCov, hβSurj, hTrace,
    ⟨hθS, f, hf, hfθ, hβy⟩, ePlane, hChart, hForm, hResidual⟩

open ClassFieldTheory ClassFieldTheory.Brauer KummerTheory ProCGroups.ProC
open scoped MonoidAlgebra

/-- The residual complement of the original integral marked plane has a
projective hyperbolic presentation over the full actual tame quotient. The
fixed field and Kummer equivalence are constructed from the original root
and projection. The two residual marks are the reductions of the supplied
integral marks, and the form on the retained complement is its supplied cup
restriction. No comparison pairing or replacement complement is chosen. -/
theorem exists_padicFiniteExtension_residualHyperbolic_of_integralMarkedPlane
    (hp2 : p ≠ 2) (K : Type) [kField : Field K] [kAlgebra : Algebra ℚ_[p] K]
    [kFinite : FiniteDimensional ℚ_[p] K]
    [kValuation : ValuativeRel K] [kTopology : TopologicalSpace K]
    [kLocal : IsNonarchimedeanLocalField K]
    [kExtension : Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K)]
    (m : ℕ) (hm : 0 < m)
    (QK : Ideal (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier)
    [qMaximal : QK.IsMaximal] : by
  exact
    let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
    let _ : IsLocalRing (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier :=
      localNormalization_isLocalRing K (SeparableClosure K)
    let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
    let f := Module.finrank 𝓀[ℚ_[p]] 𝓀[K]
    let TK := LocalTame.TameQuotient 𝒪[K] K (SeparableClosure K) QK
    ∀ (eT : TamePresentation.Carrier (p ^ f) ≃ₜ* TK),
      (LocalTame.degree 𝒪[K] K (SeparableClosure K) QK).comp
          (ContinuousMonoidHom.toContinuousMonoidHom eT) = TamePresentation.degree (p ^ f) →
      ∀ (s : TamePresentation.Carrier (p ^ f) →ₜ* Gal(SeparableClosure K/K)),
        let π := (ContinuousMonoidHom.toContinuousMonoidHom eT.symm).comp
          (LocalTame.projection 𝒪[K] K (SeparableClosure K) QK)
        ∀ (hs : π.comp s = ContinuousMonoidHom.id (TamePresentation.Carrier (p ^ f)))
          (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f))),
          let U := (markedPreimage π J).toOpenSubgroup
          let R := ZMod (p ^ m)
          let H := ContinuousH1ZMod (p := p ^ m) (G := U)
          let Hp := ContinuousH1ZMod (p := p) (G := U)
          let Δ := TamePresentation.Carrier (p ^ f) ⧸ J.toSubgroup
          let ρ := sectionConjugationH1 (p ^ m) π s hs J.toSubgroup
          let ρp := sectionConjugationH1 p π s hs J.toSubgroup
          let mult := @Module.finrank ℚ_[p] K _ _ kAlgebra.toModule
          ∀ (χ : TamePresentation.Carrier (p ^ f) →ₜ* Rˣ)
            {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ (p ^ m)),
            (∀ g : Gal(SeparableClosure K/K), χ (π g) = hζ.autToPow K g) →
            ∀ (hJ : J.toSubgroup ≤ χ.toMonoidHom.ker),
              let χJ := QuotientGroup.lift J.toSubgroup χ.toMonoidHom hJ
              let hDiv : p ∣ p ^ m := dvd_pow_self p hm.ne'
              let red : R →+* k := ZMod.castHom hDiv k
              let r : H →ₛₗ[red] Hp :=
                { toFun := reduceZModCharacter hDiv
                  map_add' := (reduceZModCharacterAddHom hDiv).map_add
                  map_smul' := reduceZModCharacter_smul hDiv }
              let lineInv : Representation R Δ R :=
                (Algebra.lsmul R R R).toMonoidHom.comp ((Units.coeHom R).comp χJ⁻¹)
              let plane := (Representation.trivial R Δ R).prod lineInv
              ∀ (ν w : H) (a : U), ν (Additive.ofMul a) = 1 →
                (∀ x : U, (x : Gal(SeparableClosure K/K)) ∈
                  LocalTame.wildSubgroup 𝒪[K] K (SeparableClosure K) QK →
                    ν (Additive.ofMul x) = 0) →
                ∀ (S : Subrepresentation ρ)
                  (ePlane : (plane.prod S.toRepresentation).Equiv ρ),
                  (∀ x : (R × R) × S.toSubmodule,
                    let sx : H := x.2.val
                    ePlane x = x.1.1 • ν + x.1.2 • w + sx) →
                  ∀ (τp : Representation k Δ k) (Sp : Subrepresentation ρp)
                    (eReduced : (((Representation.trivial k Δ k).prod τp).prod
                      Sp.toRepresentation).Equiv ρp)
                    (_eResidual : Sp.toRepresentation.Equiv
                      (Representation.free k Δ (Fin mult))),
                    (∀ δ c, τp δ c = red (↑((χJ δ)⁻¹) : R) * c) →
                    (∀ x : (k × k) × Sp.toSubmodule,
                      let sx : Hp := x.2.val
                      eReduced x = x.1.1 • r (ePlane ((1, 0), 0)) +
                        x.1.2 • r (ePlane ((0, 1), 0)) + sx) →
                    ∀ (trp : continuousCohomologyZModPLifted p U 2 ≃+ k)
                      (bp : Hp ≃ₗ[k] Module.Dual k Hp)
                      (bpS : Sp.toSubmodule ≃ₗ[k] Module.Dual k Sp.toSubmodule),
                      (∀ x y, bp x y = trp (continuousH1CupProductLifted (p := p) (G := U) x y)) →
                      bp.toLinearMap.IsAlt →
                      (∀ δ x y, bp (ρp δ x) (ρp δ y) =
                        red (↑((χJ δ)⁻¹) : R) * bp x y) →
                      (∀ x y : Sp.toSubmodule, bpS x y = bp x.val y.val) →
                      (∀ x y : (k × k) × Sp.toSubmodule,
                        bp (eReduced x) (eReduced y) =
                          x.1.2 * y.1.1 - x.1.1 * y.1.2 + bp x.2.val y.2.val) →
                      ∃ (P : Subrepresentation ρp) (D : Subrepresentation P.toRepresentation),
                        Module.Projective k[Δ] D.quotient.asModule ∧
                        ∃ e : (Representation.hyperbolic τp D.quotient).Equiv Sp.toRepresentation,
                          ∀ x y, bpS (e x) (e y) = Representation.hyperbolicForm x y := by
  intro instCharZero instLocal instResidue f TK eT hDegree s π hs J U R H Hp Δ ρ ρp mult
    χ ζ hζ hχ hJ χJ hDiv red r lineInv plane ν w a hνa hνWild S ePlane hChart
    τp Sp eReduced eResidual hτp hCoords trp bp bpS hCup hAlt hCov hbpS hForm
  have hp : p.Prime := Fact.out
  have hm' : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.succ_le_iff.mpr hm)
  have hPower : p ^ m = p ^ (m - 1) * p := by
    rw [← pow_succ, hm']
  let ζp := ζ ^ (p ^ (m - 1))
  have hζp : IsPrimitiveRoot ζp p := IsPrimitiveRoot.pow (pow_pos hp.pos m) hζ hPower
  let χp : TamePresentation.Carrier (p ^ f) →* kˣ :=
    (ZMod.unitsMap hDiv).comp χ.toMonoidHom
  have hJp : J.toSubgroup ≤ χp.ker := by
    intro j hj
    change ZMod.unitsMap hDiv (χ j) = 1
    rw [show χ j = 1 from hJ hj, map_one]
  let χJp : Δ →* kˣ := QuotientGroup.lift J.toSubgroup χp hJp
  have hχp (g : Gal(SeparableClosure K/K)) : χp (π g) = hζp.autToPow K g := by
    change ZMod.unitsMap hDiv (χ (π g)) = hζp.autToPow K g
    rw [hχ g]
    exact autToPow_unitsMap_of_dvd hDiv hζ hζp g
  have hActp (g : Gal(SeparableClosure K/K)) :
      g ζp = ζp ^ (↑(χp (π g)) : k).val :=
    (hζp.autToPow_spec K g).symm.trans
      (congrArg (fun u : kˣ => ζp ^ (u : k).val) (hχp g).symm)
  have hFixed (g : U) : (g : Gal(SeparableClosure K/K)) ζp = ζp := by
    rw [hActp, show χp (π (g : Gal(SeparableClosure K/K))) = 1 from hJp g.property,
      Units.val_one, ZMod.val_one'' hp.ne_one, pow_one]
  let E := IntermediateField.fixedField U.toSubgroup
  have actualFixedFieldSupplier :=
    openFixedField_finite_contains_primitiveRoot K U hζp hFixed
  obtain ⟨hFinite, hFix, _⟩ := actualFixedFieldSupplier
  let : FiniteDimensional K E := hFinite
  let : TopologicalSpace E :=
    (finiteExtensionSpectralNormedField K E).toUniformSpace.toTopologicalSpace
  let : ValuativeRel E := finiteExtensionSpectralValuativeRel K E
  let : IsNonarchimedeanLocalField E := finiteExtensionSpectralIsNonarchimedeanLocalField K E
  let : Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation E) :=
    finiteExtensionSpectralValuation_hasExtension K E
  let : Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation E) :=
    ValuationTheory.DiscreteValuationField.Valuation.hasExtension_trans
      (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K) (ValuativeRel.valuation E)
  let : Algebra E (SeparableClosure E) := (separableClosure E (AlgebraicClosure E)).algebra
  let n : ℕ+ := ⟨p, hp.pos⟩
  let : Module k (Additive (PowerClassGroup E n)) := powerClassZModModule E n
  have actualKummerSupplier := exists_markedKummerPowerClassEquiv K p
    π s hs J χp hJp hζp hActp hFinite hFix
  obtain ⟨ζE, hζE, gE, eK, _, hKummer, hAction⟩ := actualKummerSupplier
  let eK : Additive (PowerClassGroup E n) ≃ₗ[k] Hp := eK
  let νp : Hp := r ν
  let wp : Hp := r w
  have hνpa : νp (Additive.ofMul a) = 1 := by
    change red (ν (Additive.ofMul a)) = 1
    exact (congrArg red hνa).trans (map_one red)
  have hνpWild (x : U) (hx : (x : Gal(SeparableClosure K/K)) ∈
      LocalTame.wildSubgroup 𝒪[K] K (SeparableClosure K) QK) :
      νp (Additive.ofMul x) = 0 := by
    change red (ν (Additive.ofMul x)) = 0
    exact (congrArg red (hνWild x hx)).trans (map_zero red)
  have hPlaneν : ePlane ((1, 0), 0) = ν := by
    have h := hChart ((1, 0), 0)
    simp only [one_smul, zero_smul, Submodule.coe_zero] at h
    exact h.trans ((congrArg (fun c : H => c + 0) (add_zero ν)).trans (add_zero ν))
  have hPlanew : ePlane ((0, 1), 0) = w := by
    have h := hChart ((0, 1), 0)
    simp only [zero_smul, one_smul, Submodule.coe_zero] at h
    exact h.trans ((congrArg (fun c : H => c + 0) (zero_add w)).trans (add_zero w))
  have hChartp (x : (k × k) × Sp.toSubmodule) :
      let sx : Hp := x.2.val
      eReduced x = x.1.1 • νp + x.1.2 • wp + sx := by
    simpa only [hPlaneν, hPlanew] using hCoords x
  have hRedχ (δ : Δ) : red (↑((χJ δ)⁻¹) : R) = (↑((χJp δ)⁻¹) : k) := by
    obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective J.toSubgroup δ
    change (↑(ZMod.unitsMap hDiv ((χ t)⁻¹)) : k) =
      (↑((ZMod.unitsMap hDiv (χ t))⁻¹) : k)
    rw [map_inv]
  have hτp' (δ : Δ) (c : k) : τp δ c = (↑((χJp δ)⁻¹) : k) * c :=
    (hτp δ c).trans (congrArg (fun z : k => z * c) (hRedχ δ))
  have hCov' := fun δ x y =>
    (hCov δ x y).trans (congrArg (fun z : k => z * bp x y) (hRedχ δ))
  with_reducible
    have hIntervalBase :=
      @exists_padicFiniteExtension_markedKummerHyperbolicComplement
        p (inferInstance : Fact p.Prime) hp2 K kField kAlgebra kFinite kValuation kTopology
        kLocal kExtension QK qMaximal
  with_reducible
    have hIntervalTame := @hIntervalBase eT hDegree s hs J
  with_reducible
    have hIntervalCup := @hIntervalTame νp a hνpa hνpWild trp bp hCup hAlt
  with_reducible
    have hIntervalField := @hIntervalCup hFinite hFix
  with_reducible
    have hIntervalRoot := @hIntervalField ζE hζE
  with_reducible
    have hIntervalLinear := @hIntervalRoot eK
  with_reducible
    have hIntervalMap := @hIntervalLinear (by apply hKummer)
  with_reducible
    have actualIntervalSupplier := @hIntervalMap χJp τp hτp' (by apply hCov') wp Sp
      eReduced eResidual hChartp hForm gE hAction
  obtain ⟨_, _, _, P, _, D, _, _, _, hProjective, e, heForm⟩ := actualIntervalSupplier
  exact ⟨P, D, hProjective, e, fun x y => (hbpS (e x) (e y)).trans (heForm x y)⟩

section FullModelComparison

open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_surjective)

variable (f n depth : ℕ) (hf : 0 < f)
variable (g : ℤ_[p]ˣ) (βmodel : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ)
variable (a b : ℤ) (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f)))
variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]

local notation "TModel" => TamePresentation.Carrier (p ^ f)
local notation "ΔModel" => TModel ⧸ J.toSubgroup
local notation "RModel" => ZMod (p ^ depth)
local notation "XModel" => (markedPreimage
  (FiniteExtensionModel.tameProjection p f n depth g βmodel a b hf) J :
    Subgroup (FiniteExtensionModel.Carrier p f n depth g βmodel a b))
local notation "HModel" => ContinuousH1ZMod (p := p ^ depth) (G := XModel)
local notation "HAr" => ContinuousH1ZMod (p := p ^ depth) (G := Γ)
local notation "HArp" => ContinuousH1ZMod (p := p) (G := Γ)

/-- The original arithmetic marked plane and residual hyperbolic complement
give a full integral cup and Bockstein comparison with the actual model.
The target form, functional, reduction and hyperbolic chart are constructed
under its same evaluation chart and selected normalized trace. The regular
isometry is returned explicitly, so no identification of the two native
generator indexings is imposed. Both marked scalar coordinates are retained. -/
theorem exists_integral_markedCupBockstein_comparison
    (hp : 2 < p) (hn : 0 < n) (hDepth : 0 < depth)
    {M₀ : ℕ} (hM : 0 < M₀) (kStage : ℕ)
    (hJ : J.toSubgroup = TamePresentation.stageKernel (p ^ f) M₀ kStage)
    (reps : ΔModel → TModel) (hReps : Function.RightInverse reps (quotientProj J))
    (χ : ΔModel →* RModelˣ)
    (hχσ : (χ (quotientProj J (TamePresentation.sigma (p ^ f))) : RModel) =
      PadicInt.toZModPow depth (g : ℤ_[p]))
    (hχτ : χ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβmodel : ∀ t : TModel, PadicInt.toZModPow depth (βmodel t : ℤ_[p]) =
      (↑((χ (quotientProj J t))⁻¹) : RModel))
    (χ₂ : ΔModel →* (ZMod (p ^ (depth * 2)))ˣ)
    (hχ₂σ : (χ₂ (quotientProj J (TamePresentation.sigma (p ^ f))) :
      ZMod (p ^ (depth * 2))) = PadicInt.toZModPow (depth * 2) (g : ℤ_[p]))
    (hχ₂τ : χ₂ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ₂ : ∀ j : ℕ, PadicInt.toZModPow (depth * 2)
      (βmodel (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ₂ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) :
          ZMod (p ^ (depth * 2))) ^ j)
    (u : XModel) (x : Fin (n + 1) → XModel)
    (hu : u.val = FiniteExtensionModel.tameSection p f n depth g βmodel a b
      (TamePresentation.sigma (p ^ f) ^ TamePresentation.frobeniusPeriod M₀ kStage))
    (hx : ∀ i, (x i).val = FiniteExtensionModel.generator p f n depth g βmodel a b (.inr i))
    (E : HModel ≃ₗ[RModel] (RModel × RModel × (Fin n → ΔModel → RModel)))
    (hEval : ∀ c, E c = (c (Additive.ofMul u), c (Additive.ofMul (x 0)),
      fun i δ => c (Additive.ofMul
        (MulAut.conjNormal (FiniteExtensionModel.tameSection p f n depth g βmodel a b
          (reps δ)) (x i.succ)))))
    (trModel : continuousCohomologyZModPLifted (p ^ depth) XModel 2 →ₗ[RModel] RModel)
    (htrModel : Function.Injective trModel)
    (hNorm : trModel (continuousH1CupClassLifted (p := p ^ depth) (G := XModel)
      (E.symm (1, 0, 0)) (E.symm (0, 1, 0))) = -1) :
    let Q : ℕ+ := ⟨p ^ depth, pow_pos (Fact.out : p.Prime).pos depth⟩
    let : CompactSpace XModel := isCompact_iff_compactSpace.mp
      (markedPreimage (FiniteExtensionModel.tameProjection p f n depth g βmodel a b hf)
        J).toOpenSubgroup.isClosed.isCompact
    let red := ZMod.castHom (dvd_pow_self p hDepth.ne') (ZMod p)
    let ηp := (Units.map red.toMonoidHom).comp χ⁻¹
    let σ₀ := quotientProj J (TamePresentation.sigma (p ^ f))
    let τ₀ := quotientProj J (TamePresentation.tau (p ^ f))
    (n % 2 ≠ 0 → Odd f ∧ ηp τ₀ ^ ((p - 1) / 2) = -1 ∧
      IsSquare (-(ηp (σ₀ * τ₀ ^ a) : ZMod p)) ∧
      ¬ IsSquare (-(ηp (σ₀ * τ₀ ^ b) : ZMod p))) →
    ∀ (ρAr : Representation RModel ΔModel HAr)
      (ρArp : Representation (ZMod p) ΔModel HArp)
      (line : Representation RModel ΔModel RModel)
      (linep : Representation (ZMod p) ΔModel (ZMod p)),
      (∀ δ c, line δ c = (↑((χ δ)⁻¹) : RModel) * c) →
      (∀ δ c, linep δ c = red (↑((χ δ)⁻¹) : RModel) * c) →
      ∀ (ν w : HAr) (trAr : continuousCohomologyZModPLifted (p ^ depth) Γ 2 ≃+ RModel)
        (bAr : HAr ≃ₗ[RModel] Module.Dual RModel HAr),
        (∀ v z, bAr v z = trAr
          (continuousH1CupProductLifted (p := p ^ depth) (G := Γ) v z)) →
        (∀ v, bAr v v = 0) →
        (∀ δ v z, bAr (ρAr δ v) (ρAr δ z) = (↑((χ δ)⁻¹) : RModel) * bAr v z) →
        ∀ (S : Subrepresentation ρAr)
          (bS : S.toSubmodule ≃ₗ[RModel] Module.Dual RModel S.toSubmodule)
          (βAr : Module.Dual RModel S.toSubmodule),
          (∀ v z : S.toSubmodule, bS v z = bAr v.val z.val) →
          Function.Surjective βAr →
          (∀ δ v, βAr (S.toRepresentation δ v) = (↑((χ δ)⁻¹) : RModel) * βAr v) →
          (∀ (c d : RModel) (v : S.toSubmodule),
            let sv : HAr := v.val
            trAr (integralBockstein Q (c • ν + d • w + sv)) = βAr v) →
          ∀ (ePlane : (((Representation.trivial RModel ΔModel RModel).prod line).prod
            S.toRepresentation).Equiv ρAr),
            (∀ z : (RModel × RModel) × S.toSubmodule,
              let sz : HAr := z.2.val
              ePlane z = z.1.1 • ν + z.1.2 • w + sz) →
            (∀ v z : (RModel × RModel) × S.toSubmodule,
              bAr (ePlane v) (ePlane z) =
                v.1.2 * z.1.1 - v.1.1 * z.1.2 + bAr v.2.val z.2.val) →
            ∀ (_eFree : (Representation.free RModel ΔModel (Fin n)).Equiv S.toRepresentation)
              (Sp : Subrepresentation ρArp)
              (rS : S.toSubmodule →ₛₗ[red] Sp.toSubmodule)
              (_eResidual : Sp.toRepresentation.Equiv
                (Representation.free (ZMod p) ΔModel (Fin n)))
              (bpS : Sp.toSubmodule ≃ₗ[ZMod p] Module.Dual (ZMod p) Sp.toSubmodule),
              Function.Surjective rS →
              (∀ v : S.toSubmodule, rS v = 0 → ∃ z : S.toSubmodule, p • z = v) →
              (∀ δ v, rS (S.toRepresentation δ v) = Sp.toRepresentation δ (rS v)) →
              (∀ v z : S.toSubmodule, red (bAr v.val z.val) = bpS (rS v) (rS z)) →
              ∀ (U₀ : Type) [AddCommGroup U₀] [Module (ZMod p) U₀]
                (ρU : Representation (ZMod p) ΔModel U₀)
                (iArith : (Representation.hyperbolic linep ρU).Equiv Sp.toRepresentation),
                (∀ v z, bpS (iArith v) (iArith z) = Representation.hyperbolicForm v z) →
                let ρModel : Representation RModel ΔModel HModel :=
                  sectionConjugationH1 (p ^ depth)
                    (FiniteExtensionModel.tameProjection p f n depth g βmodel a b hf)
                    (FiniteExtensionModel.tameSection p f n depth g βmodel a b)
                    (FiniteExtensionModel.tameProjection_comp_tameSection
                      p f n depth g βmodel a b hf) J.toSubgroup
                ∃ (fReg : S.toRepresentation.Equiv
                    (Representation.free RModel ΔModel (Fin n)))
                  (e : ρAr.Equiv ρModel),
                  (∀ z : (RModel × RModel) × S.toSubmodule,
                    e (ePlane z) = E.symm
                      (z.1.1, z.1.2, fun i δ => (fReg z.2 i).coeff δ)) ∧
                  (∀ v z : HAr,
                    trModel (continuousH1CupClassLifted (p := p ^ depth) (G := XModel)
                      (e v) (e z)) =
                    trAr (continuousH1CupProductLifted (p := p ^ depth) (G := Γ) v z)) ∧
                  (∀ v : HAr, trModel (integralBockstein (G := XModel) Q (e v)) =
                    trAr (integralBockstein (G := Γ) Q v)) ∧
                  e ν = E.symm (1, 0, 0) ∧ e w = E.symm (0, 1, 0) := by
  classical
  intro Q instCompact red ηp σ₀ τ₀ hOdd ρAr ρArp line linep hLine hLinep ν w
    trAr bAr hCupAr hAltAr hCovAr S bS βAr hbS hβAr hβArAction hTraceAr ePlane
    hChartAr hFormAr eFree Sp rS eResidual bpS hrS hKerS hActionS hPairS
    U₀ instAddU instModuleU ρU iArith hI ρModel
  let : Finite ΔModel := OpenNormalSubgroup.quotientFinite J
  let : DiscreteTopology ΔModel := QuotientGroup.discreteTopology J.isOpen
  have hpPrime : p.Prime := Fact.out
  have hβseq (j : ℕ) : PadicInt.toZModPow depth
      (βmodel (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
      (↑((χ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) : RModel) ^ j := by
    rw [hβmodel, map_pow, map_pow, ← inv_pow, Units.val_pow_eq_pow_val]
  obtain ⟨eModel, hChartModel⟩ :=
    FiniteExtensionModel.exists_integral_modelMarkedH1Representation
      p f n depth hf g βmodel a b J hp hM kStage hJ reps hReps χ hχσ hχτ hβseq
        u x E hu hx hEval line hLine
  let eModelLinear := eModel.toLinearEquiv
  obtain ⟨Bprofile, hBprofile, hBprofileSurj, hBprofileAction⟩ :=
    FiniteExtensionModel.exists_integral_modelMarkedBocksteinFunctional
      p f n depth hf g βmodel a b J hp hn hM kStage hJ reps hReps χ hχσ hχτ hβseq
        χ₂ hχ₂σ hχ₂τ hβ₂ u x hu hx E hEval trModel htrModel
  have hTarget (δ : ΔModel) (c : ZMod p) : linep δ c = (ηp δ : ZMod p) * c :=
    hLinep δ c
  obtain ⟨C, hC, hCAlt, hCAction, cp, _, _, hCPair, L, _, jModel, hJModel⟩ :=
    FiniteExtensionModel.exists_integral_modelRegularCup_nativeReduction
      p f n depth hf g βmodel a b J hp hDepth hM kStage hJ reps hReps χ hχσ hχτ
        hβmodel u x hu hx E hEval trModel htrModel hOdd linep hTarget
  let coeff : RModel[ΔModel] ≃ₗ[RModel] (ΔModel → RModel) :=
    (MonoidAlgebra.coeffLinearEquiv RModel).trans
      (Finsupp.linearEquivFunOnFinite RModel RModel ΔModel)
  let profile : (Fin n →₀ RModel[ΔModel]) ≃ₗ[RModel] (Fin n → ΔModel → RModel) :=
    (Finsupp.linearEquivFunOnFinite RModel RModel[ΔModel] (Fin n)).trans
      (LinearEquiv.piCongrRight fun _ => coeff)
  have hProfile (v : Fin n →₀ RModel[ΔModel]) (i : Fin n) (δ : ΔModel) :
      profile v i δ = (v i).coeff δ := rfl
  let γNative : Module.Dual RModel (Fin n →₀ RModel[ΔModel]) :=
    Bprofile.comp profile.toLinearMap
  have hγNative : Function.Surjective γNative := hBprofileSurj.comp profile.surjective
  have hProfileAction (δ : ΔModel) (v : Fin n →₀ RModel[ΔModel]) :
      profile (Representation.free RModel ΔModel (Fin n) δ v) =
        fun i z => profile v i (δ⁻¹ * z) := by
    funext i z
    rw [hProfile, hProfile, FiniteExtensionModel.free_coordinate_apply,
      Representation.coeff_ofMulAction]
    rfl
  have hγAction (δ : ΔModel) (v : Fin n →₀ RModel[ΔModel]) :
      γNative (Representation.free RModel ΔModel (Fin n) δ v) =
        (↑((χ δ)⁻¹) : RModel) * γNative v := by
    change Bprofile (profile (Representation.free RModel ΔModel (Fin n) δ v)) =
      (↑((χ δ)⁻¹) : RModel) * Bprofile (profile v)
    rw [hProfileAction]
    exact hBprofileAction δ (profile v)
  obtain ⟨N₀, hN₀, hNormalData⟩ :=
    TamePresentation.exists_normal_primeToP_subgroup_cyclic_primePower_quotient
      (p ^ f) (quotientProj J) (quotientProj_surjective J) p (dvd_pow_self p hf.ne')
  let : N₀.Normal := hN₀
  obtain ⟨exponent, _, hPrimeToP, hCyclic, hCard⟩ := hNormalData
  let : IsCyclic (ΔModel ⧸ N₀) := hCyclic
  have hSAlt : bS.toLinearMap.IsAlt := fun v => (hbS v v).trans (hAltAr v.val)
  have hSAction (δ : ΔModel) (v z : S.toSubmodule) :
      bS (S.toRepresentation δ v) (S.toRepresentation δ z) =
        (↑((χ δ)⁻¹) : RModel) * bS v z := by
    rw [hbS, hbS]
    exact hCovAr δ v.val z.val
  have hSPair (v z : S.toSubmodule) : red (bS v z) = bpS (rS v) (rS z) :=
    (congrArg red (hbS v z)).trans (hPairS v z)
  let rP := Representation.primePowerFreeReduction (p := p) hDepth ΔModel (Fin n)
  have hrP : Function.Surjective rP :=
    Representation.primePowerFreeReduction_surjective hDepth ΔModel (Fin n)
  have hKerP (v : Fin n →₀ RModel[ΔModel]) (hv : rP v = 0) :
      ∃ z : Fin n →₀ RModel[ΔModel], p • z = v :=
    Representation.exists_nsmul_of_primePowerFreeReduction_eq_zero
      hDepth ΔModel (Fin n) hpPrime.ne_zero v hv
  have hActionP (δ : ΔModel) (v : Fin n →₀ RModel[ΔModel]) :
      rP (Representation.free RModel ΔModel (Fin n) δ v) =
        Representation.free (ZMod p) ΔModel (Fin n) δ (rP v) :=
    Representation.primePowerFreeReduction_action hDepth ΔModel (Fin n) δ v
  obtain ⟨fReg, hRegCup, hRegBock⟩ :=
    ProCGroups.FiniteAlgebra.exists_primePower_marked_isometry_of_hyperbolic_reductions
      (U₀ := U₀) (U₁ := L.toSubmodule)
      p depth exponent (ne_of_gt hp) hDepth S.toRepresentation Sp.toRepresentation
      (Representation.free RModel ΔModel (Fin n))
      (Representation.free (ZMod p) ΔModel (Fin n)) eFree eResidual.symm
      (Representation.Equiv.refl _) (Representation.Equiv.refl _)
      rS rP hrS hrP hKerS hKerP hActionS hActionP N₀ hPrimeToP hCard χ⁻¹
      bS C.toLinearMap hSAlt hCAlt hSAction hCAction bpS hSPair cp.toLinearMap hCPair
      linep ρU L.toRepresentation iArith jModel hI hJModel βAr γNative hβAr hγNative
      hβArAction hγAction
  have hSourceForm (v z : (RModel × RModel) × S.toSubmodule) :
      bAr (ePlane v) (ePlane z) =
        v.1.2 * z.1.1 - v.1.1 * z.1.2 + bS v.2 z.2 := by
    rw [hFormAr, hbS]
  have hModelForm (v z : (RModel × RModel) × (Fin n →₀ RModel[ΔModel])) :
      trModel (continuousH1CupClassLifted (p := p ^ depth) (G := XModel)
        (eModelLinear v) (eModelLinear z)) =
        v.1.2 * z.1.1 - v.1.1 * z.1.2 + C v.2 z.2 := by
    have hChartCup := congrArg₂
      (fun c d : HModel => trModel
        (continuousH1CupClassLifted (p := p ^ depth) (G := XModel) c d))
      (hChartModel v) (hChartModel z)
    refine hChartCup.trans ?_
    rw [integral_modelMarkedCup_eq_coordinates
      p f n depth hf g βmodel a b J hp hM kStage hJ reps hReps χ hχσ hχτ hβseq
        u x hu hx E hEval trModel hNorm,
      E.apply_symm_apply, E.apply_symm_apply]
    rw [hC]
  have hSourceBock (v : (RModel × RModel) × S.toSubmodule) :
      trAr (integralBockstein (G := Γ) Q (ePlane v)) = βAr v.2 := by
    rw [hChartAr]
    exact hTraceAr v.1.1 v.1.2 v.2
  have hModelBock (v : (RModel × RModel) × (Fin n →₀ RModel[ΔModel])) :
      trModel (integralBockstein (G := XModel) Q (eModelLinear v)) = γNative v.2 := by
    have hChartBock := congrArg
      (fun c : HModel => trModel (integralBockstein (G := XModel) Q c))
      (hChartModel v)
    refine hChartBock.trans ?_
    rw [hBprofile, E.apply_symm_apply]
    rfl
  obtain ⟨e, hFullChart, hFullCup, hFullBock⟩ := Representation.exists_markedPlane_comparison
    line ρAr ρModel S.toRepresentation (Representation.free RModel ΔModel (Fin n))
    ePlane eModel fReg (fun v z => bAr v z)
    (fun v z => trModel (continuousH1CupClassLifted (p := p ^ depth) (G := XModel) v z))
    (fun v z => bS v z) (fun v z => C v z)
    (fun v => trAr (integralBockstein (G := Γ) Q v))
    (fun v => trModel (integralBockstein (G := XModel) Q v))
    βAr γNative hSourceForm hModelForm hRegCup hSourceBock hModelBock hRegBock
  have hPlaneν : ePlane ((1, 0), 0) = ν := by
    simpa only [one_smul, zero_smul, Submodule.coe_zero, add_zero] using hChartAr ((1, 0), 0)
  have hPlanew : ePlane ((0, 1), 0) = w := by
    simpa only [zero_smul, one_smul, Submodule.coe_zero, zero_add, add_zero]
      using hChartAr ((0, 1), 0)
  refine ⟨fReg, e, fun z => (hFullChart z).trans (hChartModel (z.1, fReg z.2)),
    fun v z => (hFullCup v z).trans (hCupAr v z), hFullBock, ?_, ?_⟩
  · rw [← hPlaneν, hFullChart, map_zero, hChartModel]
    rfl
  · rw [← hPlanew, hFullChart, map_zero, hChartModel]
    rfl

end FullModelComparison

end JannsenWingberg.Arithmetic
