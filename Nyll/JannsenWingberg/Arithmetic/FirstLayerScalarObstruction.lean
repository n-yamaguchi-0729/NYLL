/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.MarkedScalarTargetLift
public import Nyll.JannsenWingberg.Lifting.AbelianExtensionObstruction
public import Nyll.JannsenWingberg.Lifting.FirstLayerDuality
public import Nyll.JannsenWingberg.Lifting.ScalarAmbientKernel
public import Nyll.JannsenWingberg.Arithmetic.MarkedFirstLayerDuality
public import Nyll.JannsenWingberg.Lifting.ClassTwoPresentationComparison
public import Nyll.JannsenWingberg.Lifting.ModelFirstLayerActionCoordinates
public import Nyll.JannsenWingberg.Lifting.ModelSecondLayerActions
public import Nyll.JannsenWingberg.Cohomology.IntegralBockstein
public import Nyll.JannsenWingberg.Lifting.FiniteScalarCentralLift
public import Mathlib.Algebra.Group.Semigroup
public import Mathlib.GroupTheory.Subgroup.Center

/-! # The arithmetic first quotient and its scalar obstruction -/

public section

noncomputable section

namespace JannsenWingberg.Arithmetic

open Model ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_eq_one_iff)
open scoped IsMulCommutative

section IntegralTarget

open ClassFieldTower.ProP

attribute [local instance] continuousH1ZModModule

variable (Q : ℕ+)
variable {GAr : Type*} [Group GAr] [TopologicalSpace GAr]
  {GModel : Type*} [Group GModel] [TopologicalSpace GModel] [IsTopologicalGroup GModel]
  {T₀ : Type*} [Group T₀] [TopologicalSpace T₀]
  (πAr : GAr →ₜ* T₀) (sAr : T₀ →ₜ* GAr)
  (πModel : GModel →ₜ* T₀) (sModel : T₀ →ₜ* GModel)
  (J : OpenNormalSubgroup T₀)

local notation "R" => ZMod (Q : ℕ)
local notation "R₂" => ZMod ((Q : ℕ) ^ 2)
local notation "Δ" => T₀ ⧸ J.toSubgroup
local notation "ΓAr" => J.toSubgroup.comap πAr.toMonoidHom
local notation "ΓModel" => J.toSubgroup.comap πModel.toMonoidHom
local notation "HAr" => ContinuousH1ZMod (p := (Q : ℕ)) (G := ΓAr)
local notation "HModel" => ContinuousH1ZMod (p := (Q : ℕ)) (G := ΓModel)

/-- The actual full scalar lift defines the ambient first quotient over the same
tame quotient. Its restriction agrees with the original indexed first maps: the
scalar factor is constructed through the model's actual power--commutator kernel
and transported through the same dual comparison, without identifying the two
regular indexing conventions. The scalar kernel is the two actual power lines. -/
theorem integral_modelFirstLayer_of_scalarLift {I : Type*} [Finite I] {ι : Type*}
    (D₁ : OpenNormalSubgroup GModel)
    (κ₁ : GModel ⧸ D₁.toSubgroup →ₜ* Δ)
    (hκ₁ : κ₁.comp (quotientProj D₁) = (quotientProj J).comp πModel)
    {S : Type*} [Group S] [TopologicalSpace S]
    (q : S →* Δ) (η : T₀ →ₜ* S)
    (α : S →* MulAut (Multiplicative (ScalarRegularCoefficients (Q : ℕ) I)))
    (hα : ∀ t, q t = 1 → α t = 1) (eC : Multiplicative R₂ ≃* q.ker) :
    let E := Multiplicative (ScalarRegularCoefficients (Q : ℕ) I) ⋊[α] S
    let : TopologicalSpace E := ⊥
    let ρ := q.comp (SemidirectProduct.rightHom : E →* S)
    let A := (semidirectKernelEquiv q α hα).trans
      (eC.symm.prodCongr (MulEquiv.refl _))
    let red := (scalarCoordinateReduction (Q : ℕ) I).comp A.toMonoidHom
    ∀ (ΦModel : GModel →ₜ* E) (ΨAr : GAr →ₜ* E)
      (hΦ : ∀ y, ρ (ΦModel y) = quotientProj J (πModel y))
      (hΨ : ∀ x, ρ (ΨAr x) = quotientProj J (πAr x))
      (_ : Function.Surjective ΦModel) (_ : Function.Surjective ΨAr)
      (_ : ∀ t, ΦModel (sModel t) = SemidirectProduct.inr (η t))
      (_ : ∀ t, ΨAr (sAr t) = SemidirectProduct.inr (η t))
      (fromScalar : E →ₜ* GModel ⧸ D₁.toSubgroup)
      (_ : Function.Surjective fromScalar)
      (_ : fromScalar.comp ΦModel = quotientProj D₁)
      (_ : fromScalar.toMonoidHom.ker ≤ ρ.ker)
      (_ : ∀ z : ρ.ker, fromScalar z.val = 1 ↔ red z = 1)
      (rScalarModel : ΓModel →ₜ* ScalarFirstCoordinates (Q : ℕ) I)
      (rScalarAr : ΓAr →ₜ* ScalarFirstCoordinates (Q : ℕ) I)
      (_ : ∀ y : ΓModel, rScalarModel y = red
        ⟨ΦModel y.val, (hΦ y.val).trans (quotientProj_eq_one_iff.mpr y.property)⟩)
      (_ : ∀ x : ΓAr, red
        ⟨ΨAr x.val, (hΨ x.val).trans (quotientProj_eq_one_iff.mpr x.property)⟩ =
          rScalarAr x)
      (rModel : ΓModel →ₜ* Multiplicative (ι → R))
      (_ : Function.Surjective rModel)
      (_ : rModel.toMonoidHom.ker = closedPowerCommutator (Q : ℕ) ΓModel)
      (rAr : ΓAr →ₜ* Multiplicative (ι → R))
      (C : Module.Dual R (ι → R) ≃ₗ[R] HModel)
      (_ : ∀ (l : Module.Dual R (ι → R)) (y : ΓModel),
        C l (Additive.ofMul y) = l (rModel y).toAdd)
      (e : HModel ≃ₗ[R] HAr)
      (_ : ∀ (l : Module.Dual R (ι → R)) (x : ΓAr),
        e (C l) (Additive.ofMul x) = l (rAr x).toAdd)
      (_ : ∀ (l : Module.Dual R (R × (R × (I → R)))) (x : ΓAr),
        l (scalarFirstAdditiveCoordinates (Q : ℕ) (rScalarAr x)) =
          e (scalarFirstLayerCharacter (Q : ℕ) rScalarModel l) (Additive.ofMul x)),
      let φ := fromScalar.comp ΨAr
      Function.Surjective φ ∧
        κ₁.comp φ = (quotientProj J).comp πAr ∧
        (∀ t, φ (sAr t) = quotientProj D₁ (sModel t)) ∧
        (∀ (x : ΓAr) (y : ΓModel),
          φ x.val = quotientProj D₁ y.val ↔ rScalarAr x = rScalarModel y) ∧
        (∀ (x : ΓAr) (y : ΓModel), rAr x = rModel y →
          φ x.val = quotientProj D₁ y.val) ∧
        IsMulCommutative fromScalar.toMonoidHom.ker := by
  intro E instTopology ρ A red ΦModel ΨAr hΦ hΨ hΦSurj hΨSurj hΦSec hΨSec
    fromScalar hFromSurj hFromComp hLe hKer rScalarModel rScalarAr hScalarModel hScalarAr
    rModel hrModel hKerModel rAr C hCModel e hCAr hScalarDual φ
  let : NeZero (Q : ℕ) := ⟨Q.pos.ne'⟩
  have hFrom (y : GModel) : fromScalar (ΦModel y) = quotientProj D₁ y :=
    DFunLike.congr_fun hFromComp y
  have hOverScalar (z : E) : κ₁ (fromScalar z) = ρ z := by
    obtain ⟨y, rfl⟩ := hΦSurj z
    exact (congrArg κ₁ (hFrom y)).trans
      ((DFunLike.congr_fun hκ₁ y).trans (hΦ y).symm)
  have hRestriction (x : ΓAr) (y : ΓModel) :
      φ x.val = quotientProj D₁ y.val ↔ rScalarAr x = rScalarModel y := by
    let a : ρ.ker :=
      ⟨ΨAr x.val, (hΨ x.val).trans (quotientProj_eq_one_iff.mpr x.property)⟩
    let b : ρ.ker :=
      ⟨ΦModel y.val, (hΦ y.val).trans (quotientProj_eq_one_iff.mpr y.property)⟩
    rw [← hFrom y.val, ← hScalarAr x, hScalarModel y]
    change fromScalar a.val = fromScalar b.val ↔ red a = red b
    have h := hKer (a * b⁻¹)
    change fromScalar (a.val * b.val⁻¹) = 1 ↔ red (a * b⁻¹) = 1 at h
    rwa [map_mul, map_inv, mul_inv_eq_one, map_mul, map_inv, mul_inv_eq_one] at h
  refine ⟨hFromSurj.comp hΨSurj, ?_, ?_, hRestriction, ?_, ?_⟩
  · apply ContinuousMonoidHom.ext
    intro x
    exact (hOverScalar (ΨAr x)).trans (hΨ x)
  · intro t
    exact (congrArg fromScalar ((hΨSec t).trans (hΦSec t).symm)).trans (hFrom (sModel t))
  · obtain ⟨L, hLModel, hLAr⟩ := integralFirstLayer_scalarReduction_naturality
      (Q : ℕ) rModel hrModel hKerModel rAr C hCModel e hCAr
        rScalarModel rScalarAr hScalarDual
    intro x y hxy
    apply (hRestriction x y).2
    change scalarFirstAdditiveCoordinates (Q : ℕ) (rScalarAr x) =
      scalarFirstAdditiveCoordinates (Q : ℕ) (rScalarModel y)
    exact (hLAr x).trans
      ((congrArg (fun v : Multiplicative (ι → R) => L v.toAdd) hxy).trans (hLModel y).symm)
  · obtain ⟨eKer, _⟩ := exists_scalarAmbientKernelEquiv_of_action Q I q α hα eC
      fromScalar.toMonoidHom hLe hKer
    exact eKer.isMulCommutative.mp inferInstance

end IntegralTarget

section IntegralModelLocalLift

open ClassFieldTower.Cohomology ClassFieldTower.ProP

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime] (f n depth : ℕ) (hf : 0 < f)
variable (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
variable {GAr : Type} [Group GAr] [TopologicalSpace GAr] [IsTopologicalGroup GAr]
  [LocallyCompactSpace GAr]
variable (πAr : GAr →ₜ* TamePresentation.Carrier (p ^ f))
  (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f)))

local notation "TM" => TamePresentation.Carrier (p ^ f)
local notation "GM" => FiniteExtensionModel.Carrier p f n depth g β a b
local notation "πM" => FiniteExtensionModel.tameProjection p f n depth g β a b hf
local notation "sM" => FiniteExtensionModel.tameSection p f n depth g β a b
local notation "ΔM" => TM ⧸ J.toSubgroup
local notation "RM" => ZMod (p ^ depth)
local notation "XM" => OpenSubgroup.toSubgroup (OpenNormalSubgroup.toOpenSubgroup
  (markedPreimage πM J))
local notation "XA" => OpenSubgroup.toSubgroup (OpenNormalSubgroup.toOpenSubgroup
  (markedPreimage πAr J))
local notation "HM" => ContinuousH1ZMod (p := p ^ depth) (G := XM)
local notation "HA" => ContinuousH1ZMod (p := p ^ depth) (G := XA)

/-- The original integral cup and Bockstein comparison lifts the arithmetic
first map into the actual second model quotient. Its literal relation has the
unit scalar coefficient supplied by the same normalized trace. Composing with
the specified ambient embedding gives the local lift of the original ambient
first map, using its previously proved native restriction equality. -/
theorem exists_integral_modelSecondLayer_localLift
    {m : ℕ} (ε : Fin m ≃ Fin n × ΔM)
    (reps : ΔM → TM) (u : XM) (x : Fin (n + 1) → XM)
    (E : HM ≃ₗ[RM] (RM × RM × (Fin n → ΔM → RM)))
    (hEval : ∀ c, E c = (c (Additive.ofMul u), c (Additive.ofMul (x 0)),
      fun i δ => c (Additive.ofMul
        (MulAut.conjNormal (sM (reps δ)) (x i.succ)))))
    (rModel : XM →ₜ* Multiplicative (Fin (m + 2) → RM))
    (hrModel : Function.Surjective rModel)
    (hKerModel : rModel.toMonoidHom.ker = closedPowerCommutator (p ^ depth) XM)
    (hU : rModel u = finiteClassTwoBasis ((Model.scalarFirstCoordinatesIndex ε).symm none))
    (hX₀ : rModel (x 0) =
      finiteClassTwoBasis ((Model.scalarFirstCoordinatesIndex ε).symm (some none)))
    (hXi : ∀ (i : Fin n) (δ : ΔM),
      rModel (MulAut.conjNormal (sM (reps δ)) (x i.succ)) =
        finiteClassTwoBasis
          ((Model.scalarFirstCoordinatesIndex ε).symm (some (some (i, δ)))))
    (C : Module.Dual RM (Fin (m + 2) → RM) ≃ₗ[RM] HM)
    (hC : ∀ (l : Module.Dual RM (Fin (m + 2) → RM)) (y : XM),
      C l (Additive.ofMul y) = l (rModel y).toAdd)
    (trModel : continuousCohomologyZModPLifted (p ^ depth) XM 2 →ₗ[RM] RM)
    (hNorm : trModel (continuousH1CupClassLifted
      (p := p ^ depth) (G := XM) (E.symm (1, 0, 0)) (E.symm (0, 1, 0))) = -1)
    (e : HA ≃ₗ[RM] HM)
    (rAr : XA →ₜ* Multiplicative (Fin (m + 2) → RM))
    (hCAr : ∀ (l : Module.Dual RM (Fin (m + 2) → RM)) (z : XA),
      e.symm (C l) (Additive.ofMul z) = l (rAr z).toAdd)
    (trAr : continuousCohomologyZModPLifted (p ^ depth) XA 2 ≃+ RM) :
    let Q : ℕ+ := ⟨p ^ depth, pow_pos (Fact.out : p.Prime).pos depth⟩
    ∀ (_ : ∀ c : HA, trModel (integralBockstein Q (e c)) =
        trAr (integralBockstein Q c))
      (_ : ∀ c d : HA, trModel (continuousH1CupClassLifted (e c) (e d)) =
        trAr (continuousH1CupClassLifted c d))
      (D₁ D₂ : OpenNormalSubgroup GM)
      (φ : GAr →ₜ* GM ⧸ D₁.toSubgroup)
      (_ : ∀ (z : XA) (y : XM), rAr z = rModel y →
        φ z.val = quotientProj D₁ y.val),
    let P := Subtype (fun t : Fin (m + 2) × Fin (m + 2) => Prod.fst t < Prod.snd t)
    let chars (i : Fin (m + 2)) := continuousH1ZModRestriction (p := p ^ depth) rModel
      (finiteCoordinateCharacter i)
    let v : (Fin (m + 2) ⊕ P) → RM :=
      Sum.elim (fun i => trModel (integralBockstein Q (chars i)))
        (fun t => trModel (continuousH1CupClassLifted
          (p := p ^ depth) (G := XM) (chars t.val.1) (chars t.val.2)))
    let N := (LowerQCentral.term (G := XM) (p ^ depth) 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ (q₂ : XM ⧸ N →ₜ* Multiplicative (Fin (m + 2) → RM))
      (_ : q₂.comp j = rModel)
      (_ : (((Fin (m + 2) ⊕ P) → RM) ⧸ Submodule.span RM {v}) ≃+
        Additive q₂.toMonoidHom.ker)
      (ιC : XM ⧸ N →ₜ* GM ⧸ D₂.toSubgroup)
      (_ : ιC.comp j =
        (quotientProj D₂).comp (ProCGroups.ContinuousMonoidHom.subtype XM))
      (qAmbient : GM ⧸ D₂.toSubgroup →ₜ* GM ⧸ D₁.toSubgroup)
      (_ : qAmbient.comp (quotientProj D₂) = quotientProj D₁),
      ∃ lift : XA →ₜ* GM ⧸ D₂.toSubgroup,
        qAmbient.comp lift = φ.comp (ProCGroups.ContinuousMonoidHom.subtype XA) := by
  intro Q hBockstein hCup D₁ D₂ φ hNative P chars v N instNormal j
    q₂ hqr eRel ιC hRep qAmbient hTransition
  let actualLocallyCompactModel : LocallyCompactSpace XM :=
    (markedPreimage πM J).toOpenSubgroup.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let : LocallyCompactSpace (J.toSubgroup.comap (πM).toMonoidHom) := actualLocallyCompactModel
  let actualLocallyCompactAr : LocallyCompactSpace XA :=
    (markedPreimage πAr J).toOpenSubgroup.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let : LocallyCompactSpace (J.toSubgroup.comap πAr.toMonoidHom) := actualLocallyCompactAr
  obtain ⟨hDiscrete, hq₂, _, hCentral, _⟩ :=
    integralSecondLayerQuotient_properties Q πM J rModel hrModel hKerModel q₂ hqr
  let : DiscreteTopology (XM ⧸ N) := hDiscrete
  let qLocal : XM ⧸ N →ₜ* Multiplicative (Fin (m + 2) → ZMod (Q : ℕ)) := q₂
  let : IsMulCommutative qLocal.toMonoidHom.ker :=
    IsMulCommutative.of_comm fun x y =>
      Subtype.ext ((Subgroup.mem_center_iff (G := XM ⧸ N)).mp
        (hCentral y.property) x.val)
  have hCoefficient := FiniteExtensionModel.integralSecondLayer_relation_scalarCoefficient
    p f n depth hf g β a b J ε reps u x E hEval rModel hU hX₀ hXi C hC trModel hNorm
  let i : Fin (m + 2) ⊕ P := Sum.inr ⟨((0 : Fin (m + 2)), 1), Fin.zero_lt_one⟩
  have hv : IsUnit (v i) := hCoefficient.2
  let compare := trAr.symm.toAddMonoidHom.comp trModel.toAddMonoidHom
  obtain ⟨hBocksteinCoordinates, hCupCoordinates⟩ :=
    integralFirstLayer_compare_coordinate_cup_bockstein
      (Q := Q) (πAr := πAr) (πModel := πM) (J := J)
      rModel C hC e rAr hCAr trModel.toAddMonoidHom trAr hBockstein hCup
  obtain ⟨fLocal, hLocal⟩ := exists_integralCentralLift_of_unitClassTwoRelation
    Q qLocal hq₂ rModel rAr v eRel i hv hCentral compare
      hBocksteinCoordinates hCupCoordinates ⟨j, hqr⟩
  refine ⟨ιC.comp fLocal, ?_⟩
  apply ContinuousMonoidHom.ext
  intro z
  obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective N (fLocal z)
  have hRepresentative : j y = fLocal z := hy
  have hFirst : rAr z = rModel y :=
    (DFunLike.congr_fun hLocal z).symm.trans
      ((congrArg q₂ hRepresentative.symm).trans (DFunLike.congr_fun hqr y))
  change qAmbient (ιC (fLocal z)) = φ z.val
  calc
    qAmbient (ιC (fLocal z)) = qAmbient (ιC (j y)) :=
      congrArg (fun c => qAmbient (ιC c)) hRepresentative.symm
    _ = qAmbient (quotientProj D₂ y.val) :=
      congrArg qAmbient (DFunLike.congr_fun hRep y)
    _ = quotientProj D₁ y.val := DFunLike.congr_fun hTransition y.val
    _ = φ z.val := (hNative z y hFirst).symm

end IntegralModelLocalLift

variable (p : ℕ) [Fact p.Prime]

local notation "Gp" => Gal(SeparableClosure ℚ_[p]/ℚ_[p])
local notation "T" => TamePresentation.Carrier p
local notation "R₂" => ZMod (p ^ 2)

attribute [local instance] separableGaloisIsTopologicalGroup

/-- The direct scalar lift defines the arithmetic epimorphism onto the actual ambient
first model quotient. It preserves tame marks and the prescribed first-layer map.
Its obstruction through the scalar extension vanishes in the actual coefficient. -/
theorem modelFirstLayer_of_padic_scalarLift
    (π : Gp →ₜ* T) (s : T →ₜ* Gp) (J : OpenNormalSubgroup T) (h : ℤ_[p]ˣ)
    (D : OpenNormalSubgroup (Carrier p h))
    {S : Type} [Group S] (q : S →* T ⧸ J.toSubgroup) (β : (T ⧸ J.toSubgroup) →* R₂ˣ)
    (eC : Multiplicative R₂ ≃* q.ker)
    [TopologicalSpace (ScalarRegularTarget p q β)] [DiscreteTopology (ScalarRegularTarget p q β)]
    (Φ : Carrier p h →ₜ* ScalarRegularTarget p q β) (Ψ : Gp →ₜ* ScalarRegularTarget p q β)
    (hΦ : ∀ x, scalarRegularTargetProjection p q β (Φ x) = quotientProj J (tameProjection p h x))
    (hΨ : ∀ x, scalarRegularTargetProjection p q β (Ψ x) = quotientProj J (π x))
    (hΨSurj : Function.Surjective Ψ) (hSec : ∀ t, Ψ (s t) = Φ (tameSection p h t))
    (red : ScalarRegularTarget p q β →ₜ* (Carrier p h ⧸ D.toSubgroup))
    (hRedSurj : Function.Surjective red) (hRed : red.comp Φ = quotientProj D)
    (hLe : red.toMonoidHom.ker ≤ (scalarRegularTargetProjection p q β).ker)
    (hKer : ∀ y : (scalarRegularTargetProjection p q β).ker,
      red y.val = 1 ↔ scalarTargetReduction p q β eC y = 1)
    {hFirst : (markedPreimage π J : Subgroup Gp) →ₜ* ScalarFirstCoordinates p (T ⧸ J.toSubgroup)}
    (hFirstEq : ∀ x : (markedPreimage π J : Subgroup Gp), scalarTargetReduction p q β eC
      ⟨Ψ x.val, (hΨ x.val).trans (quotientProj_eq_one_iff.mpr x.property)⟩ = hFirst x) :
    letI : DiscreteTopology (Carrier p h ⧸ D.toSubgroup) := QuotientGroup.discreteTopology D.isOpen
    let φ := red.comp Ψ
    Function.Surjective φ ∧ (∀ t, φ (s t) = quotientProj D (tameSection p h t)) ∧
      (∀ (x : (markedPreimage π J : Subgroup Gp))
        (y : (markedPreimage (tameProjection p h) J).toSubgroup),
        φ x.val = quotientProj D y.val ↔ hFirst x = scalarTargetReduction p q β eC
          ⟨Φ y.val, (hΦ y.val).trans (quotientProj_eq_one_iff.mpr y.property)⟩) ∧
      ∃ hComm : IsMulCommutative red.toMonoidHom.ker,
        letI := hComm
        ∀ (v : (Carrier p h ⧸ D.toSubgroup) → ScalarRegularTarget p q β)
          (hv : ∀ x, red (v x) = x), AbelianExtension.pullbackClass red v hv φ = 0 := by
  let : DiscreteTopology (Carrier p h ⧸ D.toSubgroup) := QuotientGroup.discreteTopology D.isOpen
  let φ := red.comp Ψ
  have hRed' (x : Carrier p h) : red (Φ x) = quotientProj D x := DFunLike.congr_fun hRed x
  refine ⟨hRedSurj.comp hΨSurj, fun t => ?_, ?_, ?_⟩
  · change red (Ψ (s t)) = quotientProj D (tameSection p h t)
    rw [hSec, hRed']
  · intro x y
    let a : (scalarRegularTargetProjection p q β).ker :=
      ⟨Ψ x.val, (hΨ x.val).trans (quotientProj_eq_one_iff.mpr x.property)⟩
    let b : (scalarRegularTargetProjection p q β).ker :=
      ⟨Φ y.val, (hΦ y.val).trans (quotientProj_eq_one_iff.mpr y.property)⟩
    rw [← hRed', ← hFirstEq]
    change red a.val = red b.val ↔ scalarTargetReduction p q β eC a =
      scalarTargetReduction p q β eC b
    have hb := hKer (a * b⁻¹)
    change red (a.val * b.val⁻¹) = 1 ↔ scalarTargetReduction p q β eC (a * b⁻¹) = 1 at hb
    rwa [map_mul, map_inv, mul_inv_eq_one, map_mul, map_inv, mul_inv_eq_one] at hb
  · obtain ⟨e, _⟩ := exists_scalarAmbientKernelEquiv p q β eC red.toMonoidHom hLe hKer
    let hComm : IsMulCommutative red.toMonoidHom.ker := e.isMulCommutative.mp inferInstance
    refine ⟨hComm, fun v hv => ?_⟩
    exact (AbelianExtension.exists_lift_iff_extensionClass_eq_zero red v hv φ).mp ⟨Ψ, rfl⟩

end JannsenWingberg.Arithmetic
