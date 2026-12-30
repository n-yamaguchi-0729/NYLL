/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.ModelSecondLayerScalarProjection
public import Nyll.JannsenWingberg.Lifting.ModelSecondLayerIndexedPowerMap
public import Nyll.JannsenWingberg.Lifting.ModelSecondLayerActions
public import Nyll.JannsenWingberg.Lifting.ModelSecondLayerKernelProjectivity
public import Nyll.JannsenWingberg.Lifting.ModelFirstLayerActionCoordinates
public import Nyll.JannsenWingberg.Lifting.ScalarIndexedPowerProjection
public import Nyll.JannsenWingberg.Lifting.ScalarClassTwoProjection
public import Nyll.JannsenWingberg.Lifting.FiniteScalarCentralLift
public import Nyll.JannsenWingberg.Cohomology.IntegralBockstein
public import Nyll.JannsenWingberg.FiniteAlgebra.PowerExteriorTransport
public import Nyll.GaloisCohomology.ProP.ContinuousH1CupProductRestriction
public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Subrepresentation
public import Mathlib.RepresentationTheory.Basic

/-! # The actual scalar projection and its projective complement

The scalar factorization and marked coordinate presentation are the caller's
already constructed values. Their representative equations are retained while
the actual quotient supplies its module, action, and power map exactly once.
-/

public section

namespace JannsenWingberg.Model

open ClassFieldTower.ProP ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_eq_one_iff)
open scoped IsMulCommutative commutatorElement MonoidAlgebra

variable (p : ℕ) [Fact p.Prime]

/-- On the same second quotient, the retained scalar kernel map is equivariant,
has projective kernel, and admits an explicit equivariant splitting. The
coefficient comparison can use the original `eScalar`, `aMul`, and `hEval`;
none of those values is selected again in this construction. -/
theorem exists_modelSecondLayerScalarProjectiveSplit
    (hp : 2 < p) (h : ℤ_[p]ˣ) (J : OpenNormalSubgroup (TamePresentation.Carrier p))
    {d : ℕ} (ν : Fin d ≃ Option (Option (TamePresentation.Carrier p ⧸ J.toSubgroup)))
    {S Q : Type*} [Group S] [Group Q]
    (q : S →* TamePresentation.Carrier p ⧸ J.toSubgroup)
    (β : (TamePresentation.Carrier p ⧸ J.toSubgroup) →* (ZMod (p ^ 2))ˣ)
    (eC : Multiplicative (ZMod (p ^ 2)) ≃* q.ker)
    (hCentral : q.ker ≤ Subgroup.center S)
    [TopologicalSpace (ScalarRegularTarget p q β)]
    [DiscreteTopology (ScalarRegularTarget p q β)]
    (Φ : Carrier p h →ₜ* ScalarRegularTarget p q β)
    (η : TamePresentation.Carrier p →* S)
    (hMark : ∀ x, scalarRegularTargetProjection p q β (Φ x) =
      quotientProj J (tameProjection p h x))
    (hSec : ∀ t, Φ (tameSection p h t) = SemidirectProduct.inr (η t))
    (hη : ∀ t, q (η t) = quotientProj J t) :
    let X := (markedPreimage (tameProjection p h) J).toSubgroup
    let N := (LowerQCentral.term (G := X) p 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ (r : X →ₜ* Multiplicative (Fin d → ZMod p)),
      Function.Surjective r → r.toMonoidHom.ker = closedPowerCommutator p X →
      ∀ (q₂ : X ⧸ N →ₜ* Multiplicative (Fin d → ZMod p)), q₂.comp j = r →
      (∀ x : X, r x = scalarFirstCoordinatesPi p ν (scalarTargetReduction p q β eC
        ⟨Φ x.val, (hMark x.val).trans (quotientProj_eq_one_iff.mpr x.property)⟩)) →
      let B := q₂.toMonoidHom.ker
      ∀ (ΦC : X ⧸ N →ₜ* ScalarRegularTarget p q β),
        ΦC.comp j = Φ.comp (ProCGroups.ContinuousMonoidHom.subtype X) →
      ∀ (_ : ∀ x : X ⧸ N, ΦC x ∈ (scalarRegularTargetProjection p q β).ker)
        (red : ScalarRegularTarget p q β →* Q)
        (hLe : red.ker ≤ (scalarRegularTargetProjection p q β).ker)
        (eScalar : Multiplicative (ZMod p × ZMod p) ≃* red.ker),
        (∀ a, scalarTargetKernelCoordinates p q β eC
          ⟨(eScalar a).val, hLe (eScalar a).property⟩ =
            (Multiplicative.ofAdd (modPSquareInclusion p a.toAdd.1),
              Multiplicative.ofAdd (modPSquareInclusion p a.toAdd.2, 0))) →
      ∀ (aMul : B →* Multiplicative (ZMod p × ZMod p)),
        (∀ b : B, (eScalar (aMul b)).val = ΦC b.val) →
      ∀ (y : Fin d → X ⧸ N), (∀ i, q₂ (y i) = finiteClassTwoBasis i) →
      ∀ (hOrder : ν.symm none < ν.symm (some none))
        (v : (Fin d ⊕ {t : Fin d × Fin d // t.1 < t.2}) → ZMod p)
        (eRel : (((Fin d ⊕ {t : Fin d × Fin d // t.1 < t.2}) → ZMod p) ⧸
          Submodule.span (ZMod p) {v}) ≃+ Additive B),
        (∀ i, (eRel (Submodule.Quotient.mk (Pi.single (Sum.inl i) 1))).toMul.val = y i ^ p) →
        (∀ t : {t : Fin d × Fin d // t.1 < t.2},
          (eRel (Submodule.Quotient.mk (Pi.single (Sum.inr t) 1))).toMul.val =
            ⁅y t.val.1, y t.val.2⁆) →
        v (Sum.inr ⟨(ν.symm none, ν.symm (some none)), hOrder⟩) ≠ 0 →
      ∃ hc : IsMulCommutative B,
        let : IsMulCommutative B := hc
        ∃ hpB : ∀ b : B, b ^ p = 1,
          let : Module (ZMod p) (Additive B) :=
            AddCommGroup.zmodModule (fun x => hpB x.toMul)
          ∃ (ρ : Representation (ZMod p) (TamePresentation.Carrier p ⧸ J.toSubgroup)
              (Fin d → ZMod p))
            (σ : Representation (ZMod p) (TamePresentation.Carrier p ⧸ J.toSubgroup)
              (Additive B))
            (θ : (ρ.prod (exteriorSquareRepresentation ρ)).IntertwiningMap σ)
            (e : ρ.Equiv ((scalarCoordinatesRepresentation p β).prod
              (regularCoordinatesRepresentation p (TamePresentation.Carrier p ⧸ J.toSubgroup))))
            (aI : σ.IntertwiningMap (scalarCoordinatesRepresentation p β)),
            let kernel := aI.ker
            let kernelAction := kernel.toRepresentation
            ∃ (i : (scalarCoordinatesRepresentation p β).IntertwiningMap σ)
              (c : @Representation.IntertwiningMap
                (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) σ kernelAction)
              (jK : @Representation.IntertwiningMap
                (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) kernelAction σ),
              (∀ (t : TamePresentation.Carrier p) (x : X ⧸ N),
                (ρ (quotientProj J t)).toFun (q₂ x).toAdd =
                  (q₂ (secondLayerTameConjugation p h J t x)).toAdd) ∧
              (∀ (t : TamePresentation.Carrier p) (b : Additive B),
                ((σ (quotientProj J t)).toFun b).toMul.val =
                  secondLayerTameConjugation p h J t b.toMul.val) ∧
              Function.Surjective θ.toLinearMap.toFun ∧
              (∀ x : X ⧸ N, (θ.toLinearMap.toFun ((q₂ x).toAdd, 0)).toMul.val = x ^ p) ∧
              (∀ x z : X ⧸ N, (θ.toLinearMap.toFun (0, exteriorPower.ιMulti (ZMod p) 2
                ![(q₂ x).toAdd, (q₂ z).toAdd])).toMul.val = ⁅x, z⁆) ∧
              e.toLinearEquiv = scalarIndexedCoordinatesLinearEquiv p ν ∧
              aI.toLinearMap = (MonoidHom.toAdditiveLeft aMul).toZModLinearMap p ∧
              Module.Projective (ZMod p)[TamePresentation.Carrier p ⧸ J.toSubgroup]
                (@Representation.asModule (ZMod p)
                  (TamePresentation.Carrier p ⧸ J.toSubgroup) (_)
                  (_) (_) (_) (_) kernelAction) ∧
              (∀ s : ZMod p × ZMod p,
                i.toLinearMap.toFun s =
                  (transportPowerExteriorMap e θ).toLinearMap.toFun ((s, 0), 0)) ∧
              (∀ x : Additive B,
                (@AddHom.toFun (_) (_) (_) (_)
                  (@LinearMap.toAddHom (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_)
                    (@Representation.IntertwiningMap.toLinearMap
                      (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) σ kernelAction c)) x).val =
                  x - i.toLinearMap.toFun (aI.toLinearMap.toFun x)) ∧
              (∀ (x : Additive B) (hx : aI.toLinearMap.toFun x = 0),
                @AddHom.toFun (_) (_) (_) (_)
                  (@LinearMap.toAddHom (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_)
                    (@Representation.IntertwiningMap.toLinearMap
                      (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) kernelAction σ jK)) ⟨x, hx⟩ = x) ∧
              aI.comp i = Representation.IntertwiningMap.id (scalarCoordinatesRepresentation p β) ∧
              let left := @Representation.IntertwiningMap.comp
                (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_)
                σ (scalarCoordinatesRepresentation p β) σ i aI
              let right := @Representation.IntertwiningMap.comp
                (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) σ kernelAction σ jK c
              @Add.add (_)
                (@Representation.IntertwiningMap.instAdd
                  (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) σ σ)
                left right = Representation.IntertwiningMap.id σ := by
  intro X N inst j r hr hKer q₂ hqr hrFormula B ΦC hComp hInto red hLe eScalar heScalar
    aMul hEval y hy hOrder v eRel hEPow hEComm hCup
  have hOdd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (Nat.ne_of_gt hp)
  have hPower := exists_secondLayerIndexedPowerCommutatorMap p h J hOdd r hr hKer q₂ hqr
  obtain ⟨hc, hPower⟩ := hPower
  refine ⟨hc, ?_⟩
  intro instComm
  obtain ⟨hpB, hPower⟩ := hPower
  refine ⟨hpB, ?_⟩
  intro instModule
  obtain ⟨ρ, σ, θ, hρ, hσ, hθ, hPow, hComm⟩ := hPower
  have hFirst := exists_modelFirstCoordinateEquiv p h J ν q β eC hCentral Φ η
    hMark hSec hη r hr q₂ hqr hrFormula ρ hρ
  obtain ⟨e, he⟩ := hFirst
  let a : Additive B →ₗ[ZMod p] ZMod p × ZMod p :=
    (MonoidHom.toAdditiveLeft aMul).toZModLinearMap p
  have hCoordinates (x : X ⧸ N) :
      q₂ x = scalarFirstCoordinatesPi p ν
        (scalarTargetReduction p q β eC ⟨ΦC x, hInto x⟩) :=
    secondLayerScalarCoordinates_eq p h J ν q β eC Φ hMark r q₂ hqr hrFormula
      ΦC hComp hInto x
  have hq₂ : Function.Surjective q₂ :=
    (secondLayerQuotient_properties p h J r hr hKer q₂ hqr).2.1
  have hProjection := scalarPowerProjection_comp_indexedCoordinates p
    (C := X ⧸ N) (B := B) (S := S)
    (Δ := TamePresentation.Carrier p ⧸ J.toSubgroup) (Q := Q)
    ν q₂.toMonoidHom hq₂ B.subtype q β eC red hLe eScalar heScalar
    ΦC.toMonoidHom hInto aMul hEval hCoordinates θ.toLinearMap hPow hComm
  have hIntertwining := exists_modelSecondLayerScalarIntertwiningMap p ν β ρ σ e he θ hθ a
    hProjection
  obtain ⟨aI, haI, ha⟩ := hIntertwining
  refine ⟨ρ, σ, θ, e, aI, ?_⟩
  intro kernel kernelAction
  have hProjective : Module.Projective
      (ZMod p)[TamePresentation.Carrier p ⧸ J.toSubgroup]
      (@Representation.asModule (ZMod p) (TamePresentation.Carrier p ⧸ J.toSubgroup)
        (_) (_) (_) (_) (_) kernelAction) :=
    projective_modelSecondLayerScalarKernel p hp
      (C := X ⧸ N) (B := B) ν β ρ σ e he θ hθ q₂.toMonoidHom B.subtype
      Subtype.val_injective y hy hOrder hPow hComm v eRel hEPow hEComm hCup aI ha
  have hSplit := exists_modelSecondLayerScalarSplit p β ρ σ e θ aI ha
  obtain ⟨i, c, jK, hi, hcK, hjK, hAI, hDecomp⟩ := hSplit
  exact ⟨i, c, jK, hρ, hσ, hθ, hPow, hComm, he, haI,
    hProjective, hi, hcK, (fun x hx => hjK ⟨x, hx⟩), hAI, hDecomp⟩

end JannsenWingberg.Model

namespace JannsenWingberg.FiniteExtensionModel

open ClassFieldTower.ProP ClassFieldTower.Cohomology ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_eq_one_iff)
open scoped IsMulCommutative commutatorElement MonoidAlgebra

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime] (f n depth : ℕ) (hf : 0 < f)
variable (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f)))

local notation "T" => TamePresentation.Carrier (p ^ f)
local notation "Δ" => T ⧸ J.toSubgroup
local notation "R" => ZMod (p ^ depth)
local notation "π" => tameProjection p f n depth g β a b hf
local notation "sectionT" => tameSection p f n depth g β a b
local notation "X" => (markedPreimage π J : Subgroup (Carrier p f n depth g β a b))
local notation "H" => ContinuousH1ZMod (p := p ^ depth) (G := X)
local notation "I" => Fin n × Δ

/-- The retained full second-layer presentation splits its actual scalar kernel
map over the original finite tame quotient. The first-coordinate chart is obtained
from the same `E`, `r` and `C`; the literal relation uses the same normalized trace.
Only the two scalar coordinates of `red Φ` enter the power projection. The
original quotient, its kernel module, ambient actions, and `aMul` are retained. -/
theorem exists_integral_modelSecondLayerScalarProjectiveSplit
    (hp : 2 < p) [Finite Δ] {M : ℕ} (hM : 0 < M) (k : ℕ)
    (hJ : J.toSubgroup = TamePresentation.stageKernel (p ^ f) M k)
    (reps : Δ → T) (hReps : Function.RightInverse reps (quotientProj J))
    (χ : Δ →* Rˣ)
    (hχσ : (χ (quotientProj J (TamePresentation.sigma (p ^ f))) : R) =
      PadicInt.toZModPow depth (g : ℤ_[p]))
    (hχτ : χ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZModPow depth
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) : R) ^ j)
    (u : X) (x : Fin (n + 1) → X)
    (E : H ≃ₗ[R] (R × R × (Fin n → Δ → R)))
    (hu : u.val = sectionT
      (TamePresentation.sigma (p ^ f) ^ TamePresentation.frobeniusPeriod M k))
    (hx : ∀ i, (x i).val = generator p f n depth g β a b (.inr i))
    (hEval : ∀ c, E c = (c (Additive.ofMul u), c (Additive.ofMul (x 0)),
      fun i δ => c (Additive.ofMul
        (MulAut.conjNormal (sectionT (reps δ)) (x i.succ)))))
    {m : ℕ} (ε : Fin m ≃ I)
    (r : X →ₜ* Multiplicative (Fin (m + 2) → R)) (hr : Function.Surjective r)
    (hKer : r.toMonoidHom.ker = closedPowerCommutator (p ^ depth) X)
    (hU : r u = finiteClassTwoBasis ((Model.scalarFirstCoordinatesIndex ε).symm none))
    (hX₀ : r (x 0) =
      finiteClassTwoBasis ((Model.scalarFirstCoordinatesIndex ε).symm (some none)))
    (hXi : ∀ (i : Fin n) (δ : Δ),
      r (MulAut.conjNormal (sectionT (reps δ)) (x i.succ)) =
        finiteClassTwoBasis
          ((Model.scalarFirstCoordinatesIndex ε).symm (some (some (i, δ)))))
    (C : Module.Dual R (Fin (m + 2) → R) ≃ₗ[R] H)
    (hC : ∀ (l : Module.Dual R (Fin (m + 2) → R)) (z : X),
      C l (Additive.ofMul z) = l (r z).toAdd)
    (tr : continuousCohomologyZModPLifted (p ^ depth) X 2 →ₗ[R] R)
    (hNorm : tr (continuousH1CupClassLifted
      (p := p ^ depth) (G := X) (E.symm (1, 0, 0)) (E.symm (0, 1, 0))) = -1) :
    let Q : ℕ+ := ⟨p ^ depth, pow_pos (Fact.out : p.Prime).pos depth⟩
    let P := Subtype (fun t : Fin (m + 2) × Fin (m + 2) => Prod.fst t < Prod.snd t)
    let chars (i : Fin (m + 2)) :=
      continuousH1ZModRestriction (p := p ^ depth) r (finiteCoordinateCharacter i)
    let v : (Fin (m + 2) ⊕ P) → R :=
      Sum.elim (fun i => tr (integralBockstein Q (chars i)))
        (fun t => tr (continuousH1CupClassLifted
          (p := p ^ depth) (G := X) (chars t.val.1) (chars t.val.2)))
    let N := (LowerQCentral.term (G := X) (p ^ depth) 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ (q₂ : X ⧸ N →ₜ* Multiplicative (Fin (m + 2) → R)), q₂.comp j = r →
      let B := q₂.toMonoidHom.ker
      ∀ (y : Fin (m + 2) → X ⧸ N), (∀ i, q₂ (y i) = finiteClassTwoBasis i) →
      ∀ (eRel : (((Fin (m + 2) ⊕ P) → R) ⧸ Submodule.span R {v}) ≃+ Additive B),
      (∀ i, (eRel (Submodule.Quotient.mk (Pi.single (Sum.inl i) 1))).toMul.val =
        y i ^ (p ^ depth)) →
      (∀ t : P, (eRel (Submodule.Quotient.mk (Pi.single (Sum.inr t) 1))).toMul.val =
        ⁅y t.val.1, y t.val.2⁆) →
      ∀ hc : IsMulCommutative B,
      let : IsMulCommutative B := hc
      ∀ hBQ : ∀ z : B, z ^ (p ^ depth) = 1,
      let : Module R (Additive B) := AddCommGroup.zmodModule (fun z => hBQ z.toMul)
      ∀ (ρ : Representation R Δ (Fin (m + 2) → R)) (σ : Representation R Δ (Additive B))
        (θ : (ρ.prod (exteriorSquareRepresentation ρ)).IntertwiningMap σ),
      (∀ (t : Carrier p f n depth g β a b) (z : X ⧸ N),
        ρ (quotientProj J (π t)) (q₂ z).toAdd =
          (q₂ (secondLayerAmbientConjugation Q π J t z)).toAdd) →
      Function.Surjective θ.toLinearMap.toFun →
      (∀ z : X ⧸ N,
        (θ.toLinearMap.toFun ((q₂ z).toAdd, 0)).toMul.val = z ^ (p ^ depth)) →
      (∀ z w : X ⧸ N, (θ.toLinearMap.toFun (0, exteriorPower.ιMulti R 2
        ![(q₂ z).toAdd, (q₂ w).toAdd])).toMul.val = ⁅z, w⁆) →
      ∀ (τ : Representation R Δ R), (∀ δ z, τ δ z = (χ δ : R) * z) →
      ∀ {Target : Type*} [Group Target] [TopologicalSpace Target]
        {First : Type*} [Group First]
        (δTarget : Target →* Δ)
        (A : δTarget.ker ≃* Model.ScalarKernelCoordinates (p ^ depth) I)
        (Φ : Carrier p f n depth g β a b →ₜ* Target)
        (hMark : ∀ z, δTarget (Φ z) = quotientProj J (π z))
        (r₀ : X →ₜ* Model.ScalarFirstCoordinates (p ^ depth) I),
      (∀ z : X, r₀ z = Model.scalarCoordinateReduction (p ^ depth) I
        (A ⟨Φ z.val, (hMark z.val).trans (quotientProj_eq_one_iff.mpr z.property)⟩)) →
      (∀ z : X, ((r₀ z).1.toAdd, (r₀ z).2.toAdd.1) =
        (E.symm (1, 0, 0) (Additive.ofMul z), E.symm (0, 1, 0) (Additive.ofMul z))) →
      ∀ (fromScalar : Target →* First) (hLe : fromScalar.ker ≤ δTarget.ker)
        (eScalar : Multiplicative (R × R) ≃* fromScalar.ker),
      (∀ z, A ⟨(eScalar z).val, hLe (eScalar z).property⟩ =
        (Multiplicative.ofAdd (integralSquareInclusion Q z.toAdd.1),
          Multiplicative.ofAdd (integralSquareInclusion Q z.toAdd.2, 0))) →
      ∀ (ΦC : X ⧸ N →ₜ* Target),
      ΦC.comp j = Φ.comp (ProCGroups.ContinuousMonoidHom.subtype X) →
      ∀ (_hInto : ∀ z, ΦC z ∈ δTarget.ker)
        (aMul : B →* Multiplicative (R × R)),
      (∀ z : B, (eScalar (aMul z)).val = ΦC z.val) →
      let ρS := (Representation.trivial R Δ R).prod τ
      let ρF := (Representation.free R Δ (Fin n)).dual
      ∃ (e : ρ.Equiv (ρS.prod ρF)) (aI : σ.IntertwiningMap ρS),
        (∀ z, (e z).1 = (z 0, z 1)) ∧
        aI.toLinearMap = (MonoidHom.toAdditiveLeft aMul).toZModLinearMap (p ^ depth) ∧
        Module.Projective R[Δ]
          (@Representation.asModule R Δ (_) (_) (_) (_) (_) aI.ker.toRepresentation) ∧
        ∃ (i : ρS.IntertwiningMap σ)
          (c : @Representation.IntertwiningMap
            R Δ (_) (_) (_) (_) (_) (_) (_) (_) σ aI.ker.toRepresentation)
          (jK : @Representation.IntertwiningMap
            R Δ (_) (_) (_) (_) (_) (_) (_) (_) aI.ker.toRepresentation σ),
          (∀ z, i.toLinearMap.toFun z =
            (transportPowerExteriorMap e θ).toLinearMap.toFun ((z, 0), 0)) ∧
          (∀ z : Additive B,
            (@AddHom.toFun (_) (_) (_) (_)
              (@LinearMap.toAddHom (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_)
                (@Representation.IntertwiningMap.toLinearMap
                  (_) (_) (_) (_) (_) (_) (_) (_) (_) (_)
                  σ aI.ker.toRepresentation c)) z).val =
              z - i.toLinearMap.toFun (aI.toLinearMap.toFun z)) ∧
          (∀ (x : Additive B) (hx : aI.toLinearMap.toFun x = 0),
            @AddHom.toFun (_) (_) (_) (_)
              (@LinearMap.toAddHom (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_)
                (@Representation.IntertwiningMap.toLinearMap
                  (_) (_) (_) (_) (_) (_) (_) (_) (_) (_)
                  aI.ker.toRepresentation σ jK)) ⟨x, hx⟩ = x) ∧
          aI.comp i = Representation.IntertwiningMap.id ρS ∧
          let left := @Representation.IntertwiningMap.comp
            (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_)
            σ ρS σ i aI
          let right := @Representation.IntertwiningMap.comp
            (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_)
            σ aI.ker.toRepresentation σ jK c
          @Add.add (_)
            (@Representation.IntertwiningMap.instAdd
              (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) σ σ)
            left right = Representation.IntertwiningMap.id σ := by
  intro Q P chars v N instNormal j q₂ hq B y hy eRel hEPow hEComm hc instComm hBQ
    instModule ρ σ θ hρ hθ hPow hComm τ hτ Target instTargetGroup instTargetTopology
    First instFirstGroup δTarget A Φ hMark r₀ hR₀ hR₀Scalar fromScalar hLe eScalar heScalar
    ΦC hComp hInto aMul hScalarKernel ρS ρF
  let κ := Model.scalarFirstCoordinatesIndex ε
  have hκ₀ : κ.symm none = 0 :=
    κ.symm_apply_eq.mpr (Model.scalarFirstCoordinatesIndex_zero ε).symm
  have hκ₁ : κ.symm (some none) = 1 :=
    κ.symm_apply_eq.mpr (Model.scalarFirstCoordinatesIndex_one ε).symm
  have hFirstCoordinates := exists_integral_modelFirstCoordinateEquiv
    p f n depth hf g β a b J hp hM k hJ reps hReps χ hχσ hχτ hβ
      u x E hu hx hEval κ r hr hU hX₀ hXi C hC q₂ hq ρ hρ τ hτ
  obtain ⟨e, hFree, he⟩ := hFirstCoordinates
  let : Module.Projective R[Δ] ρF.asModule := hFree
  have heChartScalar (z : Fin (m + 2) → R) : (e z).1 = (z 0, z 1) := by
    simpa only [hκ₀, hκ₁] using he z
  have hNativeScalarCharacters := integralFirstLayer_markedScalarCharacters
    p f n depth hf g β a b J κ reps u x E hEval r hU hX₀ hXi C hC
  obtain ⟨_, _, hNative⟩ := hNativeScalarCharacters
  have hNativeScalar (z : X) : ((r z).toAdd 0, (r z).toAdd 1) =
      (E.symm (1, 0, 0) (Additive.ofMul z), E.symm (0, 1, 0) (Additive.ofMul z)) := by
    simpa only [hκ₀, hκ₁] using hNative z
  let l : (Fin (m + 2) → R) →ₗ[R] R × R :=
    (LinearMap.proj (0 : Fin (m + 2))).prod (LinearMap.proj 1)
  have hj : Function.Surjective j := QuotientGroup.mk'_surjective N
  have hCoordinates (z : X ⧸ N) :
      l (q₂ z).toAdd =
        ((Model.scalarCoordinateReduction (p ^ depth) I (A ⟨ΦC z, hInto z⟩)).1.toAdd,
          (Model.scalarCoordinateReduction (p ^ depth) I (A ⟨ΦC z, hInto z⟩)).2.toAdd.1) := by
    obtain ⟨t, rfl⟩ := hj z
    have hTarget : (⟨ΦC (j t), hInto (j t)⟩ : δTarget.ker) =
        ⟨Φ t.val, (hMark t.val).trans (quotientProj_eq_one_iff.mpr t.property)⟩ :=
      Subtype.ext (DFunLike.congr_fun hComp t)
    rw [hTarget, ← hR₀ t]
    change ((q₂ (j t)).toAdd 0, (q₂ (j t)).toAdd 1) =
      ((r₀ t).1.toAdd, (r₀ t).2.toAdd.1)
    rw [show q₂ (j t) = r t from DFunLike.congr_fun hq t]
    exact (hNativeScalar t).trans (hR₀Scalar t).symm
  let aScalar : Additive B →ₗ[R] R × R :=
    (MonoidHom.toAdditiveLeft aMul).toZModLinearMap (p ^ depth)
  have hq₂ : Function.Surjective q₂ :=
    (integralSecondLayerQuotient_properties Q π J r hr hKer q₂ hq).2.1
  have hProjection := @Model.scalarPowerProjection_comp_integralClassTwoPowerCommutator Q I
    (_) (_) (_) (_) (_) (_) (_) (_)
    (inferInstance : Module R (Fin (m + 2) → R)) instModule (_) (_)
    q₂.toMonoidHom hq₂ B.subtype δTarget.ker A fromScalar hLe eScalar heScalar
      ΦC.toMonoidHom hInto aScalar (fun z => hScalarKernel z.toMul)
      l hCoordinates θ.toLinearMap hPow hComm
  have hIntertwinerSupplier := Model.exists_integralSecondLayerScalarIntertwiningMap
    ρ σ ρS ρF e 0 1 heChartScalar θ hθ aScalar hProjection
  obtain ⟨aI, haI, ha⟩ := hIntertwinerSupplier
  have hCup : IsUnit (v (Sum.inr ⟨((0 : Fin (m + 2)), 1), Fin.zero_lt_one⟩)) :=
    (integralSecondLayer_relation_scalarCoefficient
      p f n depth hf g β a b J ε reps u x E hEval r hU hX₀ hXi C hC tr hNorm).2
  have hOdd : Odd (Q : ℕ) := ((Fact.out : p.Prime).odd_of_ne_two (Nat.ne_of_gt hp)).pow
  have hProjective : Module.Projective R[Δ] aI.ker.toRepresentation.asModule :=
    @Model.projective_integralSecondLayerScalarKernel Q hOdd
      (_) (_) (_) (_) (_) (_) (inferInstance : Finite Δ)
      (_) (_) (_) (_) instModule ρ σ ρS ρF hFree e 0 1
      Fin.zero_lt_one heChartScalar θ hθ q₂.toMonoidHom B.subtype Subtype.val_injective
      y hy hPow hComm v eRel hEPow hEComm hCup aI ha
  have hFinalSplitSupplier :=
    Model.exists_integralSecondLayerScalarSplit ρS ρF σ
      (transportPowerExteriorMap e θ) aI ha
  obtain ⟨i, c, jK, hi, hcK, hjK, hAI, hDecomp⟩ := hFinalSplitSupplier
  exact ⟨e, aI, heChartScalar, haI, hProjective, i, c, jK, hi, hcK,
    (fun x hx => hjK ⟨x, hx⟩), hAI, hDecomp⟩

end JannsenWingberg.FiniteExtensionModel
