/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.MarkedEvaluationCharacter
public import Nyll.JannsenWingberg.Arithmetic.FirstLayerScalarObstruction
public import Nyll.JannsenWingberg.Arithmetic.InitialTameStage
public import Nyll.JannsenWingberg.Arithmetic.DirectScalarTargetLift
public import Nyll.JannsenWingberg.Arithmetic.MarkedFirstLayerDuality
public import Nyll.JannsenWingberg.Lifting.FirstLayerDuality
public import Nyll.JannsenWingberg.Lifting.FirstLayerFiniteness
public import Nyll.JannsenWingberg.Lifting.SecondLayerFiniteness
public import Nyll.JannsenWingberg.Lifting.ClassTwoPresentationComparison
public import Nyll.JannsenWingberg.Lifting.ClassTwoQuotient
public import Nyll.JannsenWingberg.Lifting.MarkedFiniteQuotientCompactness
public import Nyll.JannsenWingberg.Lifting.ModelScalarTarget
public import Nyll.JannsenWingberg.Lifting.ModelScalarAmbientReduction
public import Nyll.JannsenWingberg.Lifting.ModelMarkedScalarRestriction
public import Nyll.JannsenWingberg.Lifting.ModelScalarFirstLayer
public import Nyll.JannsenWingberg.Lifting.ModelSecondLayerPresentation
public import Nyll.JannsenWingberg.Lifting.ModelSecondLayerActions
public import Nyll.JannsenWingberg.Lifting.ModelSecondLayerAmbientKernel
public import Nyll.JannsenWingberg.Lifting.ModelSecondLayerScalarProjection
public import Nyll.JannsenWingberg.Lifting.ModelSecondLayerScalarProjectiveSplit
public import Nyll.JannsenWingberg.Lifting.ModelSecondLayerScalarCoefficient
public import Nyll.JannsenWingberg.Lifting.ModelSecondLayerAmbientCoefficient
public import Nyll.JannsenWingberg.Lifting.DiscreteIntegralCoefficients
public import Nyll.JannsenWingberg.Lifting.AbelianExtensionObstruction
public import Nyll.JannsenWingberg.Lifting.ProjectiveComplementLift
public import Nyll.JannsenWingberg.Lifting.InitialLayerDescent
public import Nyll.JannsenWingberg.Lifting.ScalarAmbientKernel
public import Nyll.JannsenWingberg.Tame.DegreeCover
public import Nyll.ProCGroups.Categorical.QuotientPullbackEquivalences
import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Order.BoundedOrder.Lattice

/-! # The marked initial wild layers from a comparison with the model -/

public section

namespace JannsenWingberg.Arithmetic

open CategoryTheory SchemeTheory EtaleFundamentalGroups.Inertia
open LocalFieldTheory.DiscreteValuationField.Examples.Qp ProCGroups ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)
open ArithmeticTame CyclotomicMarking LowerQCentral
open ClassFieldTower.ProP ClassFieldTower.Cohomology ContinuousCohomology ClassFormation
open scoped MonoidAlgebra IsMulCommutative

attribute [local instance] continuousH1ZModModule

/-- Transport the selected scalar target along the coefficient equality,
retaining its original tame marking, section, and marked generators. -/
private theorem exists_modelScalarTarget_of_coefficient_eq
    (p : ℕ) [Fact p.Prime] (f n depth : ℕ) (hf : 0 < f)
    (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ)
    (a b : ℤ) (hp : 2 < p)
    (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f))) : by
  classical
  exact
    let hpPrime : p.Prime := Fact.out
    let T := TamePresentation.Carrier (p ^ f)
    let R := ZMod (p ^ depth)
    let Δ := T ⧸ J.toSubgroup
    let _ : Finite Δ := OpenNormalSubgroup.quotientFinite J
    let _ : DiscreteTopology Δ := QuotientGroup.discreteTopology J.isOpen
    let GX := FiniteExtensionModel.Carrier p f n depth g β a b
    let πX := FiniteExtensionModel.tameProjection p f n depth g β a b hf
    let sX := FiniteExtensionModel.tameSection p f n depth g β a b
    ∀ (χ : Δ →* Rˣ)
      (_ : (χ (quotientProj J (TamePresentation.sigma (p ^ f))) : R) =
        PadicInt.toZModPow depth (g : ℤ_[p]))
      (_ : χ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
      (_ : ∀ j : ℕ, PadicInt.toZModPow depth
        (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
          (↑((χ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) : R) ^ j)
      (χ₂ : Δ →* (ZMod (p ^ (depth * 2)))ˣ)
      (_ : (χ₂ (quotientProj J (TamePresentation.sigma (p ^ f))) :
        ZMod (p ^ (depth * 2))) =
          PadicInt.toZModPow (depth * 2) (g : ℤ_[p]))
      (_ : χ₂ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
      (_ : ∀ j : ℕ, PadicInt.toZModPow (depth * 2)
        (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
          (↑((χ₂ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) :
            ZMod (p ^ (depth * 2))) ^ j)
      (period : ℕ) (hPeriod : 0 < period)
      (_ : quotientProj J (TamePresentation.sigma (p ^ f)) ^ period = 1)
      (_ : ∀ t : T, quotientProj J t = 1 →
        ∃ v : ClassFormation.ZHat,
          ClassFormation.zHatMulNat period v =
            (TamePresentation.degree (p ^ f) t).toAdd)
      (N : ℕ) (hN : p ^ (depth * 2) = N),
      let χN := (Units.map (ZMod.ringEquivCongr hN).toMonoidHom).comp χ₂
      let hCover := Nat.mul_pos hPeriod (hN ▸ pow_pos hpPrime.pos (depth * 2))
      let S := TamePresentation.DegreeCover (quotientProj J) hCover
      let q := (TamePresentation.degreeCoverProjection (quotientProj J) hCover).toMonoidHom
      let η := TamePresentation.degreeCoverMap (quotientProj J) hCover
      ∃ α : S →* MulAut (Multiplicative (ZMod N × ((Fin n × Δ) → R))),
        (∀ (t : S) (z : Multiplicative (ZMod N × ((Fin n × Δ) → R))),
          (α t z).toAdd = ((χN (q t) : ZMod N) * z.toAdd.1,
            fun j : Fin n × Δ => z.toAdd.2 (j.1, j.2 * q t))) ∧
        (∀ t, q t = 1 → α t = 1) ∧
        let Target := Multiplicative (ZMod N × ((Fin n × Δ) → R)) ⋊[α] S
        let : TopologicalSpace Target := ⊥
        ∃ (Φ : GX →ₜ* Target) (c : q.ker) (eC : Multiplicative (ZMod N) ≃* q.ker),
          Function.Surjective Φ ∧
          (∀ z, q (Φ z).right = quotientProj J (πX z)) ∧
          (∀ t, Φ (sX t) = SemidirectProduct.inr (η t)) ∧
          Φ (FiniteExtensionModel.generator p f n depth g β a b (.inr 0)) =
            SemidirectProduct.inl (Multiplicative.ofAdd ((1 : ZMod N), 0)) ∧
          (∀ i : Fin n,
            Φ (FiniteExtensionModel.generator p f n depth g β a b (.inr i.succ)) =
              SemidirectProduct.inl
                (Multiplicative.ofAdd ((0 : ZMod N), Pi.single (i, 1) 1))) ∧
          c.val = η (TamePresentation.sigma (p ^ f)) ^ period ∧
          eC (Multiplicative.ofAdd 1) = c ∧
          Φ (sX (TamePresentation.sigma (p ^ f) ^ period)) =
            SemidirectProduct.inr c.val := by
  classical
  intro hpPrime T R Δ instFiniteΔ instDiscreteΔ GX πX sX
    χ hχσ hχτ hβseq χ₂ hχ₂σ hχ₂τ hβ₂
    period hPeriod hPeriodσ hDegree N hN
  subst N
  have hχN : (Units.map
      (ZMod.ringEquivCongr (rfl : p ^ (depth * 2) = p ^ (depth * 2))).toMonoidHom).comp
        χ₂ = χ₂ := by
    apply MonoidHom.ext
    intro δ
    apply Units.ext
    exact ZMod.ringEquivCongr_refl_apply (χ₂ δ : ZMod (p ^ (depth * 2)))
  have hSingle (i : Fin n) :
      (let _ : DecidableEq (Fin n × Δ) := Classical.typeDecidableEq _
       Pi.single (M := fun _ : Fin n × Δ => R) (i, 1) (1 : R)) =
        Pi.single (M := fun _ : Fin n × Δ => R) (i, 1) (1 : R) := by
    funext j
    by_cases hj : j = (i, 1)
    · subst j
      simp only [Pi.single_eq_same]
    · have hNative :=
        @Pi.single_eq_of_ne (Fin n × Δ) (fun _ => R)
          (fun _ => inferInstanceAs (Zero R))
          (Classical.typeDecidableEq _) (i, 1) j hj (1 : R)
      exact hNative.trans
        (Pi.single_eq_of_ne (M := fun _ : Fin n × Δ => R) hj (1 : R)).symm
  simpa only [hχN, hSingle] using FiniteExtensionModel.exists_modelScalarTarget
    p hp f n depth (depth * 2) hf g β a b (quotientProj J)
      (OpenNormalSubgroup.quotientProj_surjective J) χ χ₂ hχσ hχτ hβseq
      hχ₂σ hχ₂τ hβ₂ period hPeriod hPeriodσ hDegree


/-- The selected equivariant kernel splitting transports to the actual
extension coefficients and combines the scalar and local lifts. -/
private theorem exists_ambientLift_of_equivariantKernelSplit.{u, v}
    {G E E' Q Δ V S : Type u} {R : Type v}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group E] [TopologicalSpace E] [DiscreteTopology E]
    [Group E'] [TopologicalSpace E'] [DiscreteTopology E']
    [Group Q] [TopologicalSpace Q] [DiscreteTopology Q]
    [Group Δ] [TopologicalSpace Δ] [DiscreteTopology Δ] [Finite Δ]
    [CommRing R] [AddCommGroup V] [moduleV : Module R V]
    [AddCommGroup S] [moduleS : Module R S]
    (q : E →ₜ* Q) [IsMulCommutative q.toMonoidHom.ker]
    (q' : E' →ₜ* Q) [IsMulCommutative q'.toMonoidHom.ker]
    (f : E →ₜ* E') (hf : ∀ e, q' (f e) = q e)
    (s : Q → E) (hs : ∀ x, q (s x) = x)
    (r : G →ₜ* Q) (U : OpenSubgroup G)
    (hScalar : ∃ z : G →ₜ* E', q'.comp z = r)
    (hLocal : ∃ z : U.toSubgroup →ₜ* E,
      q.comp z = r.comp (ProCGroups.ContinuousMonoidHom.subtype U.toSubgroup))
    (κ : G →ₜ* Δ) (hκ : Function.Surjective κ)
    (hU : U.toSubgroup = κ.toMonoidHom.ker)
    (σ : Representation R Δ V) (τ : Representation R Δ S)
    (a : σ.IntertwiningMap τ)
    [TopologicalSpace a.ker.toSubmodule] [DiscreteTopology a.ker.toSubmodule]
    (hProjective : Module.Projective R[Δ] a.ker.toRepresentation.asModule)
    (i : τ.IntertwiningMap σ)
    (c : Representation.IntertwiningMap σ a.ker.toRepresentation)
    (j : Representation.IntertwiningMap a.ker.toRepresentation σ)
    (hAI : a.comp i = Representation.IntertwiningMap.id τ)
    (hSplit : i.comp a + j.comp c = Representation.IntertwiningMap.id σ) : by
  exact
    let t := f ∘ s
    let ht : ∀ x, q' (t x) = x := fun x => (hf (s x)).trans (hs x)
    let X := TopRep.res r.toMonoidHom (AbelianExtension.coefficient q s hs)
    let Y := TopRep.res r.toMonoidHom (AbelianExtension.coefficient q' t ht)
    let m : X ⟶ Y := (TopRep.resFunctor r.toMonoidHom).map
      (AbelianExtension.coefficientMap q s hs q' t ht f hf (fun _ => rfl))
    ∀ (eB : V ≃+ X) (eS : S ≃+ Y),
      (∀ (g : G) (b : V), X.ρ g (eB b) = eB (σ (κ g) b)) →
      (∀ b : V, m (eB b) = eS (a.toLinearMap.toFun b)) →
      ∃ z : G →ₜ* E, q.comp z = r := by
  intro t ht X Y m eB eS hB hm
  let : DiscreteTopology X :=
    (inferInstance : DiscreteTopology (Additive q.toMonoidHom.ker))
  let : DiscreteTopology Y :=
    (inferInstance : DiscreteTopology (Additive q'.toMonoidHom.ker))
  let nativeKernel := @Representation.IntertwiningMap.ker
    (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) a
  let nativeSubmodule := @Subrepresentation.toSubmodule
    (_) (_) (_) (_) (_) (_) (_) (_) nativeKernel
  let υ := @Subrepresentation.toRepresentation
    (_) (_) (_) (_) (_) (_) (_) (_) nativeKernel
  let Ccoef := discreteIntegralTopRep (υ.comp κ.toMonoidHom)
  obtain ⟨iTop, cTop, jTop, _, _, _, hSplitTop⟩ :=
    exists_discreteIntegralCoefficientSplit κ.toMonoidHom σ τ υ a i c j
      (fun z => DFunLike.congr_fun hAI z) (fun z => DFunLike.congr_fun hSplit z)
      eB eS hB m hm
  let : Module R Ccoef := (inferInstance : Module R nativeSubmodule)
  let : DiscreteTopology Ccoef := inferInstanceAs (DiscreteTopology nativeSubmodule)
  let ρC : Representation R Δ Ccoef := υ
  let : Module.Projective R[Δ] ρC.asModule := hProjective
  have hCcoef (x : G) (z : Ccoef) : Ccoef.ρ x z = ρC (κ x) z :=
    discreteIntegralTopRep_action_apply (υ.comp κ.toMonoidHom) x z
  exact AbelianExtension.exists_lift_of_scalarLift_of_projectiveComplement
    q q' f hf s hs r U hScalar hLocal κ hκ hU Ccoef ρC hCcoef
      iTop cTop jTop hSplitTop

/-- The retained ambient and scalar kernel coordinates identify the actual
pulled-back extension coefficients with the selected action and scalar map. -/
private theorem exists_secondLayer_additiveCoefficientComparison
    (Qcoef : ℕ+)
    {GModel GAr T V ScalarTarget : Type}
    [Group GModel] [TopologicalSpace GModel] [IsTopologicalGroup GModel]
    [Group GAr] [TopologicalSpace GAr]
    [Group T] [TopologicalSpace T]
    [Group V] [TopologicalSpace V]
    [Group ScalarTarget] [TopologicalSpace ScalarTarget]
    [DiscreteTopology ScalarTarget]
    (πX : GModel →ₜ* T) (πAr : GAr →ₜ* T)
    (J : OpenNormalSubgroup T)
    (D₁ D₂ : OpenNormalSubgroup GModel)
    (κ₁ : (GModel ⧸ D₁.toSubgroup) →ₜ* (T ⧸ J.toSubgroup))
    (hκ₁ : κ₁.comp (quotientProj D₁) = (quotientProj J).comp πX)
    (φ : GAr →ₜ* (GModel ⧸ D₁.toSubgroup))
    (hOver : κ₁.comp φ = (quotientProj J).comp πAr)
    (ΦModel : GModel →ₜ* ScalarTarget)
    (toScalar : (GModel ⧸ D₂.toSubgroup) →ₜ* ScalarTarget)
    (fromScalar : ScalarTarget →ₜ* (GModel ⧸ D₁.toSubgroup))
    (qAmbient : (GModel ⧸ D₂.toSubgroup) →ₜ* (GModel ⧸ D₁.toSubgroup))
    (hTo : toScalar.comp (quotientProj D₂) = ΦModel)
    (hFrom : fromScalar.comp ΦModel = quotientProj D₁)
    (hTransition : qAmbient.comp (quotientProj D₂) = quotientProj D₁)
    (sec : (GModel ⧸ D₁.toSubgroup) → (GModel ⧸ D₂.toSubgroup))
    (hsec : ∀ z, qAmbient (sec z) = z) : by
  exact
    let X := (markedPreimage πX J).toSubgroup
    let N := (LowerQCentral.term (G := X) (Qcoef : ℕ) 2).topologicalClosure
    let _ : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ (q₂ : X ⧸ N →ₜ* V),
      let B₂ := q₂.toMonoidHom.ker
      ∀ (ιC : X ⧸ N →ₜ* (GModel ⧸ D₂.toSubgroup))
        (ΦC : X ⧸ N →ₜ* ScalarTarget),
        (ιC.comp j =
          (quotientProj D₂).comp (ProCGroups.ContinuousMonoidHom.subtype X)) →
        (ΦC.comp j =
          ΦModel.comp (ProCGroups.ContinuousMonoidHom.subtype X)) →
        ∀ (eB : B₂ ≃* qAmbient.toMonoidHom.ker),
          (∀ z : B₂, (eB z).val = ιC z.val) →
        ∀ (eScalar :
            Multiplicative (ZMod (Qcoef : ℕ) × ZMod (Qcoef : ℕ)) ≃*
              fromScalar.toMonoidHom.ker)
          (aMul : B₂ →*
            Multiplicative (ZMod (Qcoef : ℕ) × ZMod (Qcoef : ℕ))),
          (∀ z : B₂, (eScalar (aMul z)).val = ΦC z.val) →
        ∀ (hcB : IsMulCommutative B₂),
          let _ : IsMulCommutative qAmbient.toMonoidHom.ker :=
            eB.isMulCommutative.mp hcB
          let _ : IsMulCommutative fromScalar.toMonoidHom.ker :=
            eScalar.isMulCommutative.mp inferInstance
          ∀ (σEval : (T ⧸ J.toSubgroup) → Additive B₂ → Additive B₂),
            (∀ (x : GModel) (z : Additive B₂),
              (σEval (quotientProj J (πX x)) z).toMul.val =
                secondLayerAmbientConjugation Qcoef πX J x z.toMul.val) →
          ∀ (aEval : Additive B₂ →
              ZMod (Qcoef : ℕ) × ZMod (Qcoef : ℕ)),
            (∀ z : Additive B₂, aEval z = (aMul z.toMul).toAdd) →
            ∃ hfScalar : ∀ z, fromScalar (toScalar z) = qAmbient z,
              let secScalar := toScalar ∘ sec
              let hsecScalar : ∀ z, fromScalar (secScalar z) = z :=
                fun z => (hfScalar (sec z)).trans (hsec z)
              let Xcoef := TopRep.res φ.toMonoidHom
                (AbelianExtension.coefficient qAmbient sec hsec)
              let Ycoef := TopRep.res φ.toMonoidHom
                (AbelianExtension.coefficient fromScalar secScalar hsecScalar)
              let mCoef : Xcoef ⟶ Ycoef :=
                (TopRep.resFunctor φ.toMonoidHom).map
                  (AbelianExtension.coefficientMap
                    qAmbient sec hsec fromScalar secScalar hsecScalar
                    toScalar hfScalar (fun _ => rfl))
              let eBAdd : Additive B₂ ≃+ Xcoef := eB.toAdditive
              let eScalarAdd :
                  (ZMod (Qcoef : ℕ) × ZMod (Qcoef : ℕ)) ≃+ Ycoef :=
                eScalar.toAdditive
              (∀ (x : GAr) (z : Additive B₂),
                Xcoef.ρ x (eBAdd z) =
                  eBAdd (σEval (quotientProj J (πAr x)) z)) ∧
              (∀ z : Additive B₂,
                mCoef (eBAdd z) = eScalarAdd (aEval z)) := by
  intro X N instNormal j q₂ B₂ ιC ΦC hRep hComp eB heB eScalar aMul
    hScalarKernel hcB instAmbientComm instScalarComm σEval hσ aEval haEval
  obtain ⟨hfScalar, hCoefficient⟩ :=
    exists_integralSecondLayerScalarCoefficientMap_formula
      Qcoef πX J D₁ D₂ ΦModel toScalar fromScalar qAmbient
        hTo hFrom hTransition q₂ ιC ΦC hRep hComp
        eB heB eScalar aMul hScalarKernel hcB
  refine ⟨hfScalar, ?_⟩
  intro secScalar hsecScalar Xcoef Ycoef mCoef eBAdd eScalarAdd
  constructor
  · intro x z
    exact integralSecondLayerAmbientKernel_pullbackCoefficient_action
      Qcoef πX πAr J D₁ D₂ κ₁ hκ₁ φ hOver
        q₂ ιC hRep qAmbient hTransition eB heB hcB
        (fun δ z => (σEval δ (Additive.ofMul z)).toMul)
        (fun x z => hσ x (Additive.ofMul z))
        sec hsec x z.toMul
  · intro z
    change AbelianExtension.coefficientMap
      qAmbient sec hsec fromScalar secScalar hsecScalar
      toScalar hfScalar (fun _ => rfl) (Additive.ofMul (eB z.toMul)) =
        Additive.ofMul (eScalar (Multiplicative.ofAdd (aEval z)))
    exact (hCoefficient sec hsec z.toMul).trans
      ((congrArg
        (fun v : ZMod (Qcoef : ℕ) × ZMod (Qcoef : ℕ) =>
          Additive.ofMul (eScalar (Multiplicative.ofAdd v)))
        (haEval z)).symm)

/-- Transport the selected scalar first coordinates through the original
marked cohomology comparison and lift them to the same full scalar target. -/
private theorem exists_directScalarLift_of_markedComparison
    (p : ℕ) [Fact p.Prime] (f n depth : ℕ) (hf : 0 < f)
    {GAr GModel S : Type}
    [Group GAr] [TopologicalSpace GAr] [IsTopologicalGroup GAr]
    [Group GModel] [TopologicalSpace GModel] [IsTopologicalGroup GModel]
    [Group S] [TopologicalSpace S] [DiscreteTopology S]
    (πAr : GAr →ₜ* TamePresentation.Carrier (p ^ f))
    (sAr : TamePresentation.Carrier (p ^ f) →ₜ* GAr)
    (hsAr : πAr.comp sAr =
      ContinuousMonoidHom.id (TamePresentation.Carrier (p ^ f)))
    (πX : GModel →ₜ* TamePresentation.Carrier (p ^ f))
    (sX : TamePresentation.Carrier (p ^ f) →ₜ* GModel)
    (hsX : πX.comp sX =
      ContinuousMonoidHom.id (TamePresentation.Carrier (p ^ f)))
    (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f)))
    [Finite (TamePresentation.Carrier (p ^ f) ⧸ J.toSubgroup)]
    (period : ℕ)
    (dT : J.toSubgroup →ₜ* ClassFormation.ZHatMul)
    (hdT : ∀ t : J.toSubgroup,
      ClassFormation.zHatMulNat period (dT t).toAdd =
        (TamePresentation.degree (p ^ f) t.val).toAdd)
    (aT : J.toSubgroup)
    (haT : aT.val = TamePresentation.sigma (p ^ f) ^ period)
    (hdaT : dT aT = Multiplicative.ofAdd (1 : ClassFormation.ZHat))
    (ηCover : TamePresentation.Carrier (p ^ f) →ₜ* S)
    (qTarget : S →* (TamePresentation.Carrier (p ^ f) ⧸ J.toSubgroup))
    (hηCover : ∀ t, qTarget (ηCover t) = quotientProj J t)
    (χ₂sq : (TamePresentation.Carrier (p ^ f) ⧸ J.toSubgroup) →*
      (ZMod ((p ^ depth) ^ 2))ˣ)
    (α : S →* MulAut (Multiplicative
      (Model.ScalarRegularCoefficients (p ^ depth)
        (Fin n × (TamePresentation.Carrier (p ^ f) ⧸ J.toSubgroup)))))
    (hAction : ∀ t z, (α t z).toAdd =
      ((χ₂sq (qTarget t) : ZMod ((p ^ depth) ^ 2)) * z.toAdd.1,
        fun j : Fin n ×
            (TamePresentation.Carrier (p ^ f) ⧸ J.toSubgroup) =>
          z.toAdd.2 (j.1, j.2 * qTarget t)))
    (hαker : ∀ t, qTarget t = 1 → α t = 1)
    (eC : Multiplicative (ZMod ((p ^ depth) ^ 2)) ≃* qTarget.ker)
    (heCStage : (eC (Multiplicative.ofAdd 1)).val = ηCover aT.val) : by
  exact
    let R := ZMod (p ^ depth)
    let Δ := TamePresentation.Carrier (p ^ f) ⧸ J.toSubgroup
    let DX := markedPreimage πX J
    let XModel := DX.toSubgroup
    let UAr := (markedPreimage πAr J).toOpenSubgroup
    let XAr := UAr.toSubgroup
    let ρAr := sectionConjugationH1 (p ^ depth) πAr sAr hsAr J.toSubgroup
    let ρModel := sectionConjugationH1 (p ^ depth) πX sX hsX J.toSubgroup
    ∀ (r₀ : XModel →ₜ* Model.ScalarFirstCoordinates (p ^ depth) (Fin n × Δ)),
      Function.Surjective r₀ →
      ∀ (uM : XModel),
        r₀ uM = (Multiplicative.ofAdd 1, 1) →
      ∀ (E : ContinuousH1ZMod (p := p ^ depth) (G := XModel) ≃ₗ[R]
          (R × R × (Fin n → Δ → R))),
        (E (Model.scalarFirstLayerCharacter (p ^ depth) r₀
          (LinearMap.fst R R (R × ((Fin n × Δ) → R)))) = (1, 0, 0)) →
        (E (Model.scalarFirstLayerCharacter (p ^ depth) r₀
          ((LinearMap.fst R R ((Fin n × Δ) → R)).comp
            (LinearMap.snd R R (R × ((Fin n × Δ) → R))))) = (0, 1, 0)) →
        (∀ (t : TamePresentation.Carrier (p ^ f))
          (x : XModel) (i : Fin n × Δ),
          (r₀ (MulAut.conjNormal (sX t) x)).2.toAdd.2 i =
            (r₀ x).2.toAdd.2 (i.1, i.2 * quotientProj J t)) →
      ∀ (aAr : XAr),
        aAr.val = sAr (TamePresentation.sigma (p ^ f) ^ period) →
      ∀ (νAr : ContinuousH1ZMod (p := p ^ depth) (G := XAr)),
        (∀ x : XAr, x.val ∈ πAr.toMonoidHom.ker →
          νAr (Additive.ofMul x) = 0) →
      ∀ (zAr : ContinuousH1ZMod (p := (p ^ depth) ^ 2) (G := XAr)),
        (∀ (t : TamePresentation.Carrier (p ^ f)) (x : XAr),
          zAr (Additive.ofMul (MulAut.conjNormal (sAr t) x)) =
            (χ₂sq (quotientProj J t) : ZMod ((p ^ depth) ^ 2)) *
              zAr (Additive.ofMul x)) →
        let wAr := reduceZModCharacter
          (dvd_pow_self (p ^ depth) (by decide : (2 : ℕ) ≠ 0)) zAr
        ∀ (eH : ρAr.Equiv ρModel),
          eH.toLinearEquiv νAr = E.symm (1, 0, 0) →
          eH.toLinearEquiv wAr = E.symm (0, 1, 0) →
          (∀ c : ContinuousH1ZMod (p := p ^ depth) (G := XModel),
            eH.toLinearEquiv.symm c (Additive.ofMul aAr) =
              c (Additive.ofMul uM)) →
          let Target := Multiplicative
            (Model.ScalarRegularCoefficients (p ^ depth) (Fin n × Δ)) ⋊[α] S
          let _ : TopologicalSpace Target := ⊥
          let A := (semidirectKernelEquiv qTarget α hαker).trans
            (eC.symm.prodCongr (MulEquiv.refl _))
          let rTarget :=
            (Model.scalarCoordinateReduction (p ^ depth) (Fin n × Δ)).comp
              A.toMonoidHom
          ∃ rScalarAr :
              XAr →ₜ* Model.ScalarFirstCoordinates (p ^ depth) (Fin n × Δ),
            (∀ (l : Module.Dual R (R × (R × ((Fin n × Δ) → R)))) (x : XAr),
              l (Model.scalarFirstAdditiveCoordinates (p ^ depth) (rScalarAr x)) =
                eH.toLinearEquiv.symm
                  (Model.scalarFirstLayerCharacter (p ^ depth) r₀ l)
                  (Additive.ofMul x)) ∧
            ∃ (ΨAr : GAr →ₜ* Target)
              (hMarkAr : ∀ x,
                qTarget (ΨAr x).right = quotientProj J (πAr x)),
              Function.Surjective ΨAr ∧
              (∀ t, ΨAr (sAr t) = SemidirectProduct.inr (ηCover t)) ∧
              ∀ x : XAr, rTarget
                ⟨ΨAr x.val, (hMarkAr x.val).trans
                  (OpenNormalSubgroup.quotientProj_eq_one_iff.mpr x.property)⟩ =
                    rScalarAr x := by
  classical
  intro R Δ DX XModel UAr XAr ρAr ρModel
    r₀ hr₀ uM hR₀Point E hR₀DualNu hR₀DualW hR₀Regular
    aAr haAr νAr hνWildKernel zAr hzScalar wAr
    eH hENu hEW hPointEval Target targetTopology A rTarget
  let Qcoef : ℕ+ := ⟨p ^ depth, pow_pos (Fact.out : p.Prime).pos depth⟩
  let eHLinear := eH.toLinearEquiv
  have hνModel : Model.scalarFirstLayerCharacter (p ^ depth) r₀
      (LinearMap.fst R R (R × ((Fin n × Δ) → R))) =
        E.symm (1, 0, 0) := by
    apply E.injective
    exact hR₀DualNu.trans (E.apply_symm_apply (1, 0, 0)).symm
  have hwModel : Model.scalarFirstLayerCharacter (p ^ depth) r₀
      ((LinearMap.fst R R ((Fin n × Δ) → R)).comp
        (LinearMap.snd R R (R × ((Fin n × Δ) → R)))) =
          E.symm (0, 1, 0) := by
    apply E.injective
    exact hR₀DualW.trans (E.apply_symm_apply (0, 1, 0)).symm
  have hνTransport : eHLinear.symm
      (Model.scalarFirstLayerCharacter (p ^ depth) r₀
        (LinearMap.fst R R (R × ((Fin n × Δ) → R)))) = νAr := by
    exact (congrArg eHLinear.symm (hνModel.trans hENu.symm)).trans
      (eHLinear.symm_apply_apply νAr)
  have hwTransport : eHLinear.symm
      (Model.scalarFirstLayerCharacter (p ^ depth) r₀
        ((LinearMap.fst R R ((Fin n × Δ) → R)).comp
          (LinearMap.snd R R (R × ((Fin n × Δ) → R))))) = wAr := by
    exact (congrArg eHLinear.symm (hwModel.trans hEW.symm)).trans
      (eHLinear.symm_apply_apply wAr)
  obtain ⟨rScalarAr, hrScalarAr, hScalarPoint, hScalarCoords,
    hScalarRegular, hScalarDual⟩ :=
      exists_integral_scalarFirstLayerMatches_of_h1Equiv
        Qcoef n πAr sAr hsAr πX sX hsX J r₀ hr₀ aAr uM hR₀Point νAr wAr
          eH.symm hPointEval hνTransport hwTransport hR₀Regular
  have haStage :
      markedTameSectionRestriction (p ^ f) πAr sAr hsAr J aT = aAr := by
    apply Subtype.ext
    change sAr aT.val = aAr.val
    rw [haT, haAr]
  have hWildScalar (x : πAr.toMonoidHom.ker) :
      (rScalarAr (wildInMarked (p ^ f) πAr J x)).1 = 1 ∧
      (rScalarAr (wildInMarked (p ^ f) πAr J x)).2.toAdd.1 =
        integralSquareReduction Qcoef
          (zAr (Additive.ofMul (wildInMarked (p ^ f) πAr J x))) := by
    have hCoords := hScalarCoords (wildInMarked (p ^ f) πAr J x)
    refine ⟨?_, congrArg Prod.snd hCoords⟩
    apply Multiplicative.toAdd.injective
    exact (congrArg Prod.fst hCoords).trans
      (hνWildKernel _ x.property)
  obtain ⟨ΨAr, hMarkAr, hΨAr, hSecAr, hRAr⟩ :=
    exists_full_directScalarTargetLift_of_character
      p f n depth hf πAr sAr hsAr J
        period dT hdT aT hdaT ηCover qTarget hηCover χ₂sq α hAction hαker
        eC heCStage zAr hzScalar rScalarAr hrScalarAr
        (haStage.symm ▸ hScalarPoint) hWildScalar
        (fun t x i =>
          hScalarRegular t (wildInMarked (p ^ f) πAr J x) i)
  exact ⟨rScalarAr, hScalarDual, ΨAr, hMarkAr, hΨAr, hSecAr, hRAr⟩

/-- The selected marked comparison constructs both ambient wild layers and
then descends them to the original finite quotient. The native second-layer
module, the normalized trace and both original sections are retained throughout. -/
theorem exists_markedInitialLayers_of_selectedComparison
    (p : ℕ) [Fact p.Prime] (f n depth : ℕ) (hf : 0 < f)
    (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ)
    (a b : ℤ) (hp : 2 < p)
    {GAr : Type} [Group GAr] [TopologicalSpace GAr] [IsTopologicalGroup GAr]
    [CompactSpace GAr] [LocallyCompactSpace GAr] : by
  exact
    let T := TamePresentation.Carrier (p ^ f)
    let R := ZMod (p ^ depth)
    let Qcoef : ℕ+ := ⟨p ^ depth, pow_pos (Fact.out : p.Prime).pos depth⟩
    let GX := FiniteExtensionModel.Carrier p f n depth g β a b
    let πX := FiniteExtensionModel.tameProjection p f n depth g β a b hf
    let hπX := FiniteExtensionModel.tameProjection_surjective p f n depth g β a b hf
    let sX := FiniteExtensionModel.tameSection p f n depth g β a b
    let hsX := FiniteExtensionModel.tameProjection_comp_tameSection p f n depth g β a b hf
    ∀ (πAr : GAr →ₜ* T) (sAr : T →ₜ* GAr)
      (hsAr : πAr.comp sAr = ContinuousMonoidHom.id T)
      (J : OpenNormalSubgroup T),
      let Δ := T ⧸ J.toSubgroup
      let _ : Finite Δ := OpenNormalSubgroup.quotientFinite J
      let _ : DiscreteTopology Δ := QuotientGroup.discreteTopology J.isOpen
      let DX := markedPreimage πX J
      let XModel := DX.toSubgroup
      let UAr := (markedPreimage πAr J).toOpenSubgroup
      let XAr := UAr.toSubgroup
      let ρAr := sectionConjugationH1 (p ^ depth) πAr sAr hsAr J.toSubgroup
      let ρModel := sectionConjugationH1 (p ^ depth) πX sX hsX J.toSubgroup
      ∀ (kStage : ℕ)
        (_ : J.toSubgroup = TamePresentation.stageKernel (p ^ f) 1 kStage)
        (reps : Δ → T) (_ : Function.RightInverse reps (quotientProj J))
        (χ : Δ →* Rˣ)
        (_ : (χ (quotientProj J (TamePresentation.sigma (p ^ f))) : R) =
          PadicInt.toZModPow depth (g : ℤ_[p]))
        (_ : χ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
        (_ : ∀ j : ℕ, PadicInt.toZModPow depth
          (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
            (↑((χ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) : R) ^ j)
        (χ₂ : Δ →* (ZMod (p ^ (depth * 2)))ˣ)
        (_ : (χ₂ (quotientProj J (TamePresentation.sigma (p ^ f))) :
          ZMod (p ^ (depth * 2))) = PadicInt.toZModPow (depth * 2) (g : ℤ_[p]))
        (_ : χ₂ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
        (_ : ∀ j : ℕ, PadicInt.toZModPow (depth * 2)
          (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
            (↑((χ₂ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) :
              ZMod (p ^ (depth * 2))) ^ j),
        let E₂ : ZMod (p ^ (depth * 2)) ≃+* ZMod ((p ^ depth) ^ 2) :=
          ZMod.ringEquivCongr (pow_mul p depth 2)
        let χ₂sq := (Units.map E₂.toMonoidHom).comp χ₂
        ∀ (mReg : ℕ) (ε : Fin mReg ≃ Fin n × Δ)
          (uM : XModel) (xM : Fin (n + 1) → XModel)
          (E : ContinuousH1ZMod (p := p ^ depth) (G := XModel) ≃ₗ[R]
            (R × R × (Fin n → Δ → R)))
          (_ : uM.val = sX
            (TamePresentation.sigma (p ^ f) ^ TamePresentation.frobeniusPeriod 1 kStage))
          (_ : ∀ i, (xM i).val =
            FiniteExtensionModel.generator p f n depth g β a b (.inr i))
          (_ : ∀ c, E c = (c (Additive.ofMul uM), c (Additive.ofMul (xM 0)),
            fun i δ => c (Additive.ofMul (MulAut.conjNormal (sX (reps δ)) (xM i.succ)))))
          (rM : XModel →ₜ* Multiplicative (Fin (mReg + 2) → R))
          (_ : Function.Surjective rM)
          (_ : rM.toMonoidHom.ker = closedPowerCommutator (p ^ depth) XModel)
          (_ : rM uM =
            finiteClassTwoBasis ((Model.scalarFirstCoordinatesIndex ε).symm none))
          (_ : rM (xM 0) =
            finiteClassTwoBasis ((Model.scalarFirstCoordinatesIndex ε).symm (some none)))
          (_ : ∀ (i : Fin n) (δ : Δ),
            rM (MulAut.conjNormal (sX (reps δ)) (xM i.succ)) =
              finiteClassTwoBasis
                ((Model.scalarFirstCoordinatesIndex ε).symm (some (some (i, δ)))))
          (C : Module.Dual R (Fin (mReg + 2) → R) ≃ₗ[R]
            ContinuousH1ZMod (p := p ^ depth) (G := XModel))
          (_ : ∀ (l : Module.Dual R (Fin (mReg + 2) → R)) (z : XModel),
            C l (Additive.ofMul z) = l (rM z).toAdd)
          (trM : continuousCohomologyZModPLifted (p ^ depth) XModel 2 →ₗ[R] R)
          (_ : Function.Injective trM)
          (_ : trM (continuousH1CupClassLifted (p := p ^ depth) (G := XModel)
            (E.symm (1, 0, 0)) (E.symm (0, 1, 0))) = -1)
          (aAr : XAr)
          (_ : aAr.val = sAr
            (TamePresentation.sigma (p ^ f) ^ TamePresentation.frobeniusPeriod 1 kStage))
          (νAr : ContinuousH1ZMod (p := p ^ depth) (G := XAr))
          (_ : ∀ x : XAr, x.val ∈ πAr.toMonoidHom.ker →
            νAr (Additive.ofMul x) = 0)
          (zAr : ContinuousH1ZMod (p := (p ^ depth) ^ 2) (G := XAr))
          (_ : ∀ (t : T) (x : XAr),
            zAr (Additive.ofMul (MulAut.conjNormal (sAr t) x)) =
              (χ₂sq (quotientProj J t) : ZMod ((p ^ depth) ^ 2)) *
                zAr (Additive.ofMul x)),
          let wAr := reduceZModCharacter
            (dvd_pow_self (p ^ depth) (by decide : (2 : ℕ) ≠ 0)) zAr
          ∀ (trAr : continuousCohomologyZModPLifted (p ^ depth) XAr 2 ≃+ R)
            (eH : ρAr.Equiv ρModel)
            (_ : ∀ v z : ContinuousH1ZMod (p := p ^ depth) (G := XAr),
              trM (continuousH1CupClassLifted (p := p ^ depth) (G := XModel)
                (eH.toLinearEquiv v) (eH.toLinearEquiv z)) =
                trAr (continuousH1CupProductLifted (p := p ^ depth) (G := XAr) v z))
            (_ : ∀ v : ContinuousH1ZMod (p := p ^ depth) (G := XAr),
              trM (integralBockstein (G := XModel) Qcoef (eH.toLinearEquiv v)) =
                trAr (integralBockstein (G := XAr) Qcoef v))
            (_ : eH.toLinearEquiv νAr = E.symm (1, 0, 0))
            (_ : eH.toLinearEquiv wAr = E.symm (0, 1, 0))
            (_ : ∀ c : ContinuousH1ZMod (p := p ^ depth) (G := XModel),
              eH.toLinearEquiv.symm c (Additive.ofMul aAr) = c (Additive.ofMul uM))
            (U : OpenNormalSubgroup GX),
            let H := GX ⧸ U.toSubgroup
            let _ : DiscreteTopology H := QuotientGroup.discreteTopology U.isOpen
            let qU : GX →ₜ* H := quotientProj U
            let I := markedImage πX hπX U
            let marking := quotientMarking πX hπX U
            (XModel.map qU.toMonoidHom = marking.toMonoidHom.ker) →
            (∀ t ∈ J.toSubgroup, qU (sX t) = 1) →
            let W := marking.toMonoidHom.ker
            let S := ambientTerm W (p ^ depth)
            let q₁ := QuotientGroup.mk' (S 1)
            ∃ r : GAr →ₜ* H ⧸ S 1,
              Function.Surjective r ∧
              πAr.toMonoidHom.ker.map r.toMonoidHom = W.map q₁ ∧
              (∀ (u : GAr) (x : H), q₁ x = r u →
                marking x = quotientProj I (πAr u)) ∧
              ∃ r' : GAr →ₜ* H ⧸ S 2,
                (ambientTransition W (p ^ depth) (by decide : 1 ≤ 2)).comp r' = r := by
  classical
  intro T R Qcoef GX πX hπX sX hsX πAr sAr hsAr J Δ instFiniteΔ instDiscreteΔ
    DX XModel UAr XAr ρAr ρModel kStage hJ reps hReps χ hχσ hχτ hβseq
    χ₂ hχ₂σ hχ₂τ hβ₂ E₂ χ₂sq mReg ε uM xM E huM hxM hEvalM
    rM hrM hKerM hUM hX0M hXiM C hCM trM htrM hNormM
    aAr haAr νAr hνWildKernel zAr hzScalar wAr
    trAr eH hCupCompare hBockCompare hENu hEW hPointEval
    U H instDiscreteH qU I marking hImage hSection W S q₁
  have hpPrime : p.Prime := Fact.out
  have hM : 0 < (1 : ℕ) := by decide
  let : LocallyCompactSpace XAr := UAr.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let : CompactSpace XModel :=
    isCompact_iff_compactSpace.mp DX.toOpenSubgroup.isClosed.isCompact
  let eHLinear := eH.toLinearEquiv
  let : NeZero (p ^ depth) := ⟨Qcoef.pos.ne'⟩
  let : (closedPowerCommutator (p ^ depth) XModel).Normal :=
    closedPowerCommutator_normal (p ^ depth) XModel
  let eFirstQuot : powerCommutatorQuotient (p ^ depth) XModel ≃*
      Multiplicative (Fin (mReg + 2) → R) :=
    (QuotientGroup.quotientMulEquivOfEq hKerM.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective rM.toMonoidHom hrM)
  let : Finite (powerCommutatorQuotient (p ^ depth) XModel) :=
    Finite.of_injective eFirstQuot eFirstQuot.injective
  have suppliedFirstOpen :=
    exists_openNormal_closedPowerCommutator_of_finite_quotient (p ^ depth) DX
  obtain ⟨D₁, hD₁⟩ := suppliedFirstOpen
  have suppliedSecondOpen :=
    exists_openNormal_lowerQCentral_second (p ^ depth) Qcoef.pos DX
  obtain ⟨D₂, hD₂⟩ := suppliedSecondOpen
  let : DiscreteTopology (GX ⧸ D₁.toSubgroup) := QuotientGroup.discreteTopology D₁.isOpen
  let : DiscreteTopology (GX ⧸ D₂.toSubgroup) := QuotientGroup.discreteTopology D₂.isOpen
  have hD₂₁ : D₂.toSubgroup ≤ D₁.toSubgroup := by
    rw [hD₁, hD₂]
    apply Subgroup.map_mono
    exact (Subgroup.topologicalClosure_mono
      (LowerQCentral.term_antitone (p ^ depth) (by decide : 1 ≤ 2))).trans
        (lowerQCentral_first_closure (G := XModel) (p ^ depth)).le
  let qAmbient : GX ⧸ D₂.toSubgroup →ₜ* GX ⧸ D₁.toSubgroup :=
    ProCGroups.Categorical.quotientMapOfLECont D₂.toSubgroup D₁.toSubgroup hD₂₁
  have hTransition : qAmbient.comp (quotientProj D₂) = quotientProj D₁ := by
    apply ContinuousMonoidHom.ext
    intro x
    exact ProCGroups.Categorical.quotientMapOfLECont_mk
      D₂.toSubgroup D₁.toSubgroup hD₂₁ x
  have suppliedAmbientTame :=
    exists_integralFirstAmbientTameQuotient Qcoef πX J hπX D₁ hD₁
  obtain ⟨κ₁, hκ₁Surj, hκ₁, hκ₁Kernel⟩ := suppliedAmbientTame
  have hOddQ : Odd (p ^ depth) := (hpPrime.odd_of_ne_two (ne_of_gt hp)).pow
  let N₂ := (LowerQCentral.term (G := XModel) (p ^ depth) 2).topologicalClosure
  let : N₂.Normal := Subgroup.is_normal_topologicalClosure _
  let j₂ := ProCGroups.ContinuousMonoidHom.quotientMk N₂
  have suppliedSecondPresentation :=
    exists_integralSecondLayerCanonicalPresentation Qcoef πX J hπX hOddQ
      rM hrM hKerM trM htrM
  obtain ⟨q₂, yM, eRel, hq₂, hyM, hEPow, hEComm, hSecondAction⟩ :=
    suppliedSecondPresentation
  extract_lets (config := { descend := false, onlyGivenNames := true }) B₂ at hSecondAction
  obtain ⟨hcB, hSecondAction⟩ := hSecondAction
  let : IsMulCommutative B₂ := hcB
  obtain ⟨hBQ, hSecondAction⟩ := hSecondAction
  extract_lets (config := { descend := false, onlyGivenNames := true })
    nativeModule at hSecondAction
  obtain ⟨ρ, σ, θ, _, hρ, hσ, hθ, hPow, hComm, _, _, _⟩ := hSecondAction
  obtain ⟨ιC, hιC, hRep⟩ := exists_integralSecondLayerAmbientEmbedding Qcoef πX J D₂ hD₂
  obtain ⟨eB, heB⟩ := exists_integralSecondLayerAmbientKernelEquiv Qcoef πX J
    D₁ D₂ hD₁ rM hKerM q₂ hq₂ ιC hιC hRep qAmbient hTransition
  obtain ⟨rAr, hrAr, hCAr, _⟩ := exists_integralFirstLayer_dualMap_of_h1Equiv
    Qcoef rM C hCM eHLinear.symm
  let period := TamePresentation.frobeniusPeriod 1 kStage
  have hPeriod : 0 < period := TamePresentation.frobeniusPeriod_pos hM kStage
  have hDegreeData : ∃ dT : J.toSubgroup →ₜ* ClassFormation.ZHatMul,
      (∀ t : J.toSubgroup, ClassFormation.zHatMulNat period (dT t).toAdd =
        (TamePresentation.degree (p ^ f) t.val).toAdd) ∧
      ∃ aT : J.toSubgroup,
        aT.val = TamePresentation.sigma (p ^ f) ^ period ∧
        dT aT = Multiplicative.ofAdd (1 : ClassFormation.ZHat) := by
    rw [hJ]
    exact TamePresentation.exists_stage_unramifiedDegree (p ^ f) hM kStage
  obtain ⟨dT, hdT, aT, haT, hdaT⟩ := hDegreeData
  have hPeriodσ : quotientProj J (TamePresentation.sigma (p ^ f)) ^ period = 1 := by
    rw [← map_pow, ← haT]
    exact OpenNormalSubgroup.quotientProj_eq_one_iff.mpr aT.property
  have hDegree (t : T) (ht : quotientProj J t = 1) :
      ∃ v : ClassFormation.ZHat,
        ClassFormation.zHatMulNat period v = (TamePresentation.degree (p ^ f) t).toAdd :=
    ⟨(dT ⟨t, OpenNormalSubgroup.quotientProj_eq_one_iff.mp ht⟩).toAdd, hdT _⟩
  let hCover := Nat.mul_pos hPeriod (pow_pos Qcoef.pos 2)
  let SCover := TamePresentation.DegreeCover (quotientProj J) hCover
  let qTarget : SCover →* Δ :=
    (TamePresentation.degreeCoverProjection (quotientProj J) hCover).toMonoidHom
  let ηCover := TamePresentation.degreeCoverMap (quotientProj J) hCover
  have hηCover (t : T) : qTarget (ηCover t) = quotientProj J t := rfl
  have suppliedSquareTarget := exists_modelScalarTarget_of_coefficient_eq
    p f n depth hf g β a b hp J
      χ hχσ hχτ hβseq χ₂ hχ₂σ hχ₂τ hβ₂
      period hPeriod hPeriodσ hDegree
      ((p ^ depth) ^ 2) (pow_mul p depth 2)
  obtain ⟨α, hAction, hαker, hTarget⟩ := suppliedSquareTarget
  extract_lets (config := { descend := false, onlyGivenNames := true })
    Target targetTopology at hTarget
  let : Group
      (Multiplicative (Model.ScalarRegularCoefficients (p ^ depth) (Fin n × Δ)) ⋊[α] SCover) :=
    (inferInstance : Group Target)
  let : TopologicalSpace
      (Multiplicative (Model.ScalarRegularCoefficients (p ^ depth) (Fin n × Δ)) ⋊[α] SCover) :=
    targetTopology
  let : DiscreteTopology Target := ⟨rfl⟩
  let : IsTopologicalGroup Target := isTopologicalGroup_of_discreteTopology
  obtain ⟨ΦModel, cCover, eC, hΦModel, hMarkModel, hSecModel,
    hΦX0, hΦXi, hcCover, heC, hΦPeriod⟩ := hTarget
  let δTarget : Target →* Δ := qTarget.comp SemidirectProduct.rightHom
  let A := (semidirectKernelEquiv qTarget α hαker).trans
    (eC.symm.prodCongr (MulEquiv.refl _))
  have heCStage : (eC (Multiplicative.ofAdd 1)).val = ηCover aT.val := by
    exact (congrArg Subtype.val heC).trans
      (hcCover.trans
        ((map_pow ηCover (TamePresentation.sigma (p ^ f)) period).symm.trans
          (congrArg ηCover haT.symm)))
  have hΦU : ΦModel uM.val = SemidirectProduct.inr
      (eC (Multiplicative.ofAdd 1)).val := by rw [huM, hΦPeriod, heC]
  obtain ⟨r₀, hr₀, hR₀, hR₀Dual, hR₀Scalar, hR₀Regular, hR₀Point⟩ :=
    FiniteExtensionModel.exists_integral_markedScalarFirstMap
      p f n depth hf g β a b J reps hReps qTarget χ₂sq α hαker hAction eC
      uM xM E hEvalM ΦModel hΦModel hMarkModel ηCover.toMonoidHom hSecModel hηCover
      hΦU ((congrArg ΦModel (hxM 0)).trans hΦX0)
      (fun i => (congrArg ΦModel (hxM i.succ)).trans (hΦXi i))
  have suppliedScalarLift :=
    exists_directScalarLift_of_markedComparison
      p f n depth hf
      πAr sAr hsAr πX sX hsX J
      period dT hdT aT haT hdaT
      ηCover qTarget hηCover χ₂sq α hAction hαker eC heCStage
      r₀ hr₀ uM hR₀Point E
      (hR₀Dual (LinearMap.fst R R (R × ((Fin n × Δ) → R))))
      (hR₀Dual
        ((LinearMap.fst R R ((Fin n × Δ) → R)).comp
          (LinearMap.snd R R (R × ((Fin n × Δ) → R)))))
      hR₀Regular aAr haAr νAr hνWildKernel zAr hzScalar
      eH hENu hEW hPointEval
  obtain ⟨rScalarAr, hScalarDual, ΨAr, hMarkAr, hΨAr, hSecAr, hRAr⟩ :=
    suppliedScalarLift
  obtain ⟨toScalar, fromScalarRaw, hToSurj, hFromSurj, hTo, hFrom, hLe, hKernel⟩ :=
    FiniteExtensionModel.exists_integralModelScalarAmbientFactorization
      p f n depth hf g β a b J hp hM kStage hJ χ hχσ hχτ hβseq
        qTarget α hαker eC ΦModel hΦModel hMarkModel D₁ D₂ hD₁ hD₂
  let fromScalar : Target →ₜ* GX ⧸ D₁.toSubgroup := fromScalarRaw
  let φ := fromScalar.comp ΨAr
  obtain ⟨hφSurj, hOver, hTame, hScalarRestriction, hNative, hScalarComm⟩ :=
    integral_modelFirstLayer_of_scalarLift Qcoef πAr sAr πX sX J D₁ κ₁ hκ₁
      qTarget ηCover α hαker eC ΦModel ΨAr hMarkModel hMarkAr hΦModel hΨAr
      hSecModel hSecAr fromScalar hFromSurj hFrom hLe hKernel r₀ rScalarAr hR₀ hRAr
      rM hrM hKerM rAr C hCM eHLinear.symm hCAr hScalarDual
  obtain ⟨ℓAr, hLocal⟩ := exists_integral_modelSecondLayer_localLift
    p f n depth hf g β a b πAr J ε reps uM xM E hEvalM
      rM hrM hKerM hUM hX0M hXiM C hCM trM hNormM
      eHLinear rAr hCAr trAr hBockCompare hCupCompare
      D₁ D₂ φ hNative q₂ hq₂ eRel ιC hRep qAmbient hTransition
  obtain ⟨eScalar, heScalar⟩ := Model.exists_scalarAmbientKernelEquiv_of_action
    Qcoef (Fin n × Δ) qTarget α hαker eC fromScalar.toMonoidHom hLe hKernel
  obtain ⟨ΦC, aMul, hComp, hInto, hScalarKernel⟩ :=
    Model.exists_integralSecondLayerScalarKernelMap Qcoef πX J D₁ D₂ hD₁ hD₂
      δTarget ΦModel hMarkModel toScalar hTo fromScalar hFrom eScalar rM hKerM q₂ hq₂
  let τPos : Representation R Δ R :=
    (Algebra.lsmul R R R).toMonoidHom.comp ((Units.coeHom R).comp χ)
  have hτPos (δ : Δ) (z : R) : τPos δ z = (χ δ : R) * z := rfl
  let ρS := (Representation.trivial R Δ R).prod τPos
  obtain ⟨eFirst, aI, heFirstScalar, haI, hProjective, iS, cK, jK,
    hiS, hcK, hjK, hAI, hSplit⟩ :=
    FiniteExtensionModel.exists_integral_modelSecondLayerScalarProjectiveSplit
      p f n depth hf g β a b J hp hM kStage hJ reps hReps χ hχσ hχτ hβseq
      uM xM E huM hxM hEvalM ε rM hrM hKerM hUM hX0M hXiM C hCM trM hNormM
      q₂ hq₂ yM hyM eRel hEPow hEComm hcB hBQ ρ σ θ hρ hθ hPow hComm τPos hτPos
      δTarget A ΦModel hMarkModel r₀ hR₀ hR₀Scalar fromScalar.toMonoidHom hLe
      eScalar heScalar ΦC hComp hInto aMul hScalarKernel
  let : IsMulCommutative qAmbient.toMonoidHom.ker := eB.isMulCommutative.mp hcB
  let : IsMulCommutative fromScalar.toMonoidHom.ker := hScalarComm
  obtain ⟨hDiscreteSecond, _, _, _, _⟩ :=
    integralSecondLayerQuotient_properties Qcoef πX J rM hrM hKerM q₂ hq₂
  let : DiscreteTopology (XModel ⧸ N₂) := hDiscreteSecond
  have hqAmbient : Function.Surjective qAmbient := by
    intro z
    obtain ⟨x, rfl⟩ := OpenNormalSubgroup.quotientProj_surjective D₁ z
    exact ⟨quotientProj D₂ x, DFunLike.congr_fun hTransition x⟩
  obtain ⟨sec, hsec⟩ := hqAmbient.hasRightInverse
  let aILinear := @Representation.IntertwiningMap.toLinearMap
    (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) aI
  have suppliedCoefficientComparison :=
    exists_secondLayer_additiveCoefficientComparison
      Qcoef πX πAr J D₁ D₂ κ₁ hκ₁ φ hOver
        ΦModel toScalar fromScalar qAmbient hTo hFrom hTransition sec hsec
        q₂ ιC ΦC hRep hComp eB heB eScalar aMul hScalarKernel hcB
        (fun δ z => σ δ z)
        (fun x z => hσ x z)
        (fun z => aILinear z)
        (fun z => DFunLike.congr_fun haI z)
  obtain ⟨hfScalar, hCoefficientComparison⟩ := suppliedCoefficientComparison
  extract_lets (config := { descend := false, onlyGivenNames := true })
    secScalar hsecScalar Xcoef Ycoef mCoef eBAdd eScalarAdd
    at hCoefficientComparison
  let κAr := (quotientProj J).comp πAr
  have hκAr : Function.Surjective κAr :=
    (OpenNormalSubgroup.quotientProj_surjective J).comp
      (fun t => ⟨sAr t, DFunLike.congr_fun hsAr t⟩)
  have hUAr : UAr.toSubgroup = κAr.toMonoidHom.ker := by
    apply Subgroup.ext
    intro x
    change πAr x ∈ J.toSubgroup ↔ quotientProj J (πAr x) = 1
    exact (OpenNormalSubgroup.quotientProj_eq_one_iff (U := J)).symm
  obtain ⟨hB, hm⟩ := hCoefficientComparison
  obtain ⟨φ', hφ'⟩ := exists_ambientLift_of_equivariantKernelSplit
    (R := R) (V := Additive B₂) (S := R × R) (Δ := Δ)
    (moduleV := nativeModule) (moduleS := (_))
    qAmbient fromScalar toScalar hfScalar sec hsec φ UAr
      ⟨ΨAr, rfl⟩ ⟨ℓAr, hLocal⟩ κAr hκAr hUAr
      σ ρS aI hProjective iS cK jK hAI hSplit
      eBAdd eScalarAdd hB hm
  have hD₁Term : D₁.toSubgroup =
      (LowerQCentral.term (G := XModel) (p ^ depth) 1).topologicalClosure.map
        XModel.subtype := by
    simpa only [lowerQCentral_first_closure] using hD₁
  have assembled := exists_markedInitialLayers_of_ambientLift (p ^ depth)
    πAr πX sAr sX hsAr hsX J DX D₁ D₂ rfl hD₁Term hD₂
      qU (OpenNormalSubgroup.quotientProj_surjective U) marking.toMonoidHom
      (quotientProj I).toMonoidHom (fun _ => rfl) hImage hSection
      qAmbient hTransition κ₁ hκ₁ φ hφSurj hOver hTame ⟨φ', hφ'⟩
  exact assembled

end JannsenWingberg.Arithmetic
