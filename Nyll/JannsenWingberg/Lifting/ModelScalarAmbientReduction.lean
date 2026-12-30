/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.ModelScalarFirstLayer
public import Nyll.JannsenWingberg.Lifting.ScalarTargetDescent
import Nyll.ProCGroups.ProP.PowerCommutatorUniversal

/-! # The scalar quotient between the first two ambient model stages -/

public section

noncomputable section

namespace JannsenWingberg.Model

open ClassFieldTower.ProP ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup
  (quotientProj quotientProj_eq_one_iff quotientProj_surjective)

variable (p : ℕ) [Fact p.Prime]

local notation "T" => TamePresentation.Carrier p
local notation "R₂" => ZMod (p ^ 2)

/-- The concrete scalar target maps onto the first ambient model stage. Its kernel
is contained in the kernel over the tame stage, where it is exactly the kernel
of the coordinate reduction. -/
theorem exists_modelScalarAmbientReduction (hp : 2 < p) (h : ℤ_[p]ˣ)
    (J : OpenNormalSubgroup T) (χ : T ⧸ J.toSubgroup →* ℤ_[p]ˣ)
    (hχσ : χ (quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1)
    {S : Type*} [Group S] (q : S →* T ⧸ J.toSubgroup) (β : (T ⧸ J.toSubgroup) →* R₂ˣ)
    (eC : Multiplicative R₂ ≃* q.ker)
    [TopologicalSpace (ScalarRegularTarget p q β)] [DiscreteTopology (ScalarRegularTarget p q β)]
    (Φ : Carrier p h →ₜ* ScalarRegularTarget p q β) (hΦ : Function.Surjective Φ)
    (hMark : ∀ x, scalarRegularTargetProjection p q β (Φ x) = quotientProj J (tameProjection p h x))
    (D : OpenNormalSubgroup (Carrier p h))
    (hD : D.toSubgroup = let X := (markedPreimage (tameProjection p h) J).toSubgroup
      (closedPowerCommutator p X).map X.subtype) :
    ∃ red : ScalarRegularTarget p q β →ₜ* (Carrier p h ⧸ D.toSubgroup),
      Function.Surjective red ∧ red.comp Φ = quotientProj D ∧
      red.toMonoidHom.ker ≤ (scalarRegularTargetProjection p q β).ker ∧
      ∀ y : (scalarRegularTargetProjection p q β).ker,
        red y.val = 1 ↔ scalarTargetReduction p q β eC y = 1 := by
  let X := (markedPreimage (tameProjection p h) J).toSubgroup
  let : (closedPowerCommutator p X).Normal := closedPowerCommutator_normal p X
  obtain ⟨A, hA⟩ := exists_scalarTargetFirstLayerEquiv p hp h J χ hχσ hχτ hh q β eC Φ hΦ hMark
  let ρ := scalarRegularTargetProjection p q β
  let ΦX (x : X) : ρ.ker :=
    ⟨Φ x.val, (hMark x.val).trans (quotientProj_eq_one_iff.mpr x.property)⟩
  have hD' : D.toSubgroup = (closedPowerCommutator p X).map X.subtype := hD
  have hDle : D.toSubgroup ≤ X := by
    rw [hD']
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hProj (x : X) : quotientProj D x.val = 1 ↔ scalarTargetReduction p q β eC (ΦX x) = 1 := by
    change quotientProj D x.val = 1 ↔ scalarTargetReduction p q β eC
      ⟨Φ x.val, (hMark x.val).trans (quotientProj_eq_one_iff.mpr x.property)⟩ = 1
    rw [← hA x]
    rw [quotientProj_eq_one_iff]
    change x.val ∈ D.toSubgroup ↔ A (powerCommutatorQuotientMk p X x) = 1
    rw [← map_one A, A.apply_eq_iff_eq]
    change x.val ∈ D.toSubgroup ↔ x ∈ (powerCommutatorQuotientMk p X).ker
    rw [ker_powerCommutatorQuotientMk, hD']
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact (Subtype.ext hxy : y = x) ▸ hy
    · exact fun hx => ⟨x, hx, rfl⟩
  have hker : Φ.toMonoidHom.ker ≤ (quotientProj D).toMonoidHom.ker := by
    intro x hx
    have hx' : Φ x = 1 := hx
    have hxX : x ∈ X := (quotientProj_eq_one_iff (U := J)).mp
      ((hMark x).symm.trans (by rw [hx', map_one]))
    apply (hProj ⟨x, hxX⟩).2
    have h1 : ΦX ⟨x, hxX⟩ = 1 := Subtype.ext hx'
    rw [h1, map_one]
  let r := Φ.toMonoidHom.liftOfSurjective hΦ ⟨(quotientProj D).toMonoidHom, hker⟩
  let red : ScalarRegularTarget p q β →ₜ* (Carrier p h ⧸ D.toSubgroup) :=
    ⟨r, continuous_of_discreteTopology⟩
  have hComp (x : Carrier p h) : red (Φ x) = quotientProj D x := by
    exact DFunLike.congr_fun (Φ.toMonoidHom.liftOfRightInverse_comp (Function.surjInv hΦ)
      (Function.rightInverse_surjInv hΦ) ⟨(quotientProj D).toMonoidHom, hker⟩) x
  have hSurj : Function.Surjective red := by
    intro w
    obtain ⟨x, rfl⟩ := quotientProj_surjective D w
    exact ⟨Φ x, hComp x⟩
  refine ⟨red, hSurj, ContinuousMonoidHom.ext hComp, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := hΦ y
    change red (Φ x) = 1 at hy
    rw [hComp] at hy
    exact (hMark x).trans (quotientProj_eq_one_iff.mpr (hDle (quotientProj_eq_one_iff.mp hy)))
  · intro y
    obtain ⟨x, hx⟩ := hΦ y.val
    have hxX : x ∈ X := (quotientProj_eq_one_iff (U := J)).mp
      ((hMark x).symm.trans ((congrArg ρ hx).trans y.property))
    have hxY : ΦX ⟨x, hxX⟩ = y := Subtype.ext hx
    rw [← hxY]
    change red (Φ x) = 1 ↔ scalarTargetReduction p q β eC (ΦX ⟨x, hxX⟩) = 1
    rw [hComp]
    exact hProj ⟨x, hxX⟩

/-- The two scalar coordinates factor the actual second-to-first ambient model transition.
The kernel of scalar reduction is read in the marked coordinates over the tame stage. -/
theorem exists_modelScalarAmbientFactorization (hp : 2 < p) (h : ℤ_[p]ˣ)
    (J : OpenNormalSubgroup T) (χ : T ⧸ J.toSubgroup →* ℤ_[p]ˣ)
    (hχσ : χ (quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1)
    {S : Type*} [Group S] (q : S →* T ⧸ J.toSubgroup) (β : (T ⧸ J.toSubgroup) →* R₂ˣ)
    (eC : Multiplicative R₂ ≃* q.ker)
    [TopologicalSpace (ScalarRegularTarget p q β)] [DiscreteTopology (ScalarRegularTarget p q β)]
    (Φ : Carrier p h →ₜ* ScalarRegularTarget p q β) (hΦ : Function.Surjective Φ)
    (hMark : ∀ x, scalarRegularTargetProjection p q β (Φ x) = quotientProj J (tameProjection p h x))
    (D₁ D₂ : OpenNormalSubgroup (Carrier p h))
    (hD₁ : D₁.toSubgroup = let X := (markedPreimage (tameProjection p h) J).toSubgroup
      (closedPowerCommutator p X).map X.subtype)
    (hD₂ : D₂.toSubgroup = let X := (markedPreimage (tameProjection p h) J).toSubgroup
      (LowerQCentral.term (G := X) p 2).topologicalClosure.map X.subtype) :
    ∃ (toScalar : Carrier p h ⧸ D₂.toSubgroup →ₜ* ScalarRegularTarget p q β)
      (fromScalar : ScalarRegularTarget p q β →ₜ* (Carrier p h ⧸ D₁.toSubgroup)),
      Function.Surjective toScalar ∧ Function.Surjective fromScalar ∧
      toScalar.comp (quotientProj D₂) = Φ ∧ fromScalar.comp Φ = quotientProj D₁ ∧
      fromScalar.toMonoidHom.ker ≤ (scalarRegularTargetProjection p q β).ker ∧
      ∀ y : (scalarRegularTargetProjection p q β).ker,
        fromScalar y.val = 1 ↔ scalarTargetReduction p q β eC y = 1 := by
  let X := markedPreimage (tameProjection p h) J
  let ρ := scalarRegularTargetProjection p q β
  have hX : X.toSubgroup.map Φ.toMonoidHom = ρ.ker := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hMark x).trans (quotientProj_eq_one_iff.mpr hx)
    · intro hy
      obtain ⟨x, rfl⟩ := hΦ y
      exact ⟨x, (quotientProj_eq_one_iff (U := J)).mp ((hMark x).symm.trans hy), rfl⟩
  obtain ⟨toScalar, hTop, hTO⟩ := exists_modelScalarTarget_descent p h q β eC X D₂ Φ hΦ hX hD₂
  obtain ⟨fromScalar, hBottom, hFROM, hLe, hKer⟩ :=
    exists_modelScalarAmbientReduction p hp h J χ hχσ hχτ hh q β eC Φ hΦ hMark D₁ hD₁
  exact ⟨toScalar, fromScalar, hTop, hBottom, hTO, hFROM, hLe, hKer⟩

end JannsenWingberg.Model


namespace JannsenWingberg.FiniteExtensionModel

open ClassFieldTower.ProP ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup
  (quotientProj quotientProj_eq_one_iff quotientProj_surjective)

variable (p : ℕ) [Fact p.Prime] (f n depth : ℕ) (hf : 0 < f)
variable (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f)))

local notation "T" => TamePresentation.Carrier (p ^ f)
local notation "Δ" => T ⧸ J.toSubgroup
local notation "R" => ZMod (p ^ depth)
local notation "GX" => Carrier p f n depth g β a b
local notation "π" => tameProjection p f n depth g β a b hf
local notation "X" => (markedPreimage π J : Subgroup (Carrier p f n depth g β a b))

/-- The same full scalar target lies between the actual first two ambient
model quotients. Both maps are constructed from the original model map, and
the scalar kernel is exactly the original first-coordinate reduction kernel. -/
theorem exists_integralModelScalarAmbientFactorization
    (hp : 2 < p) {M : ℕ} (hM : 0 < M) (k : ℕ)
    (hJ : J.toSubgroup = TamePresentation.stageKernel (p ^ f) M k)
    (χ : Δ →* Rˣ)
    (hχσ : (χ (quotientProj J (TamePresentation.sigma (p ^ f))) : R) =
      PadicInt.toZModPow depth (g : ℤ_[p]))
    (hχτ : χ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZModPow depth
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) : R) ^ j)
    {S : Type*} [Group S] (q : S →* Δ)
    (α : S →* MulAut (Multiplicative
      (Model.ScalarRegularCoefficients (p ^ depth) (Fin n × Δ))))
    (hα : ∀ t, q t = 1 → α t = 1)
    (eC : Multiplicative (ZMod ((p ^ depth) ^ 2)) ≃* q.ker) :
    let E := Multiplicative
      (Model.ScalarRegularCoefficients (p ^ depth) (Fin n × Δ)) ⋊[α] S
    let : TopologicalSpace E := ⊥
    let ρ := q.comp (SemidirectProduct.rightHom : E →* S)
    let A := (semidirectKernelEquiv q α hα).trans
      (eC.symm.prodCongr (MulEquiv.refl _))
    let red := (Model.scalarCoordinateReduction (p ^ depth) (Fin n × Δ)).comp A.toMonoidHom
    ∀ (Φ : GX →ₜ* E) (_ : Function.Surjective Φ)
      (_hMark : ∀ z, ρ (Φ z) = quotientProj J (π z))
      (D₁ D₂ : OpenNormalSubgroup GX)
      (_ : D₁.toSubgroup = (closedPowerCommutator (p ^ depth) X).map (X).subtype)
      (_ : D₂.toSubgroup =
        (LowerQCentral.term (G := X) (p ^ depth) 2).topologicalClosure.map (X).subtype),
      ∃ (toScalar : GX ⧸ D₂.toSubgroup →ₜ* E)
        (fromScalar : E →ₜ* GX ⧸ D₁.toSubgroup),
        Function.Surjective toScalar ∧ Function.Surjective fromScalar ∧
        toScalar.comp (quotientProj D₂) = Φ ∧
        fromScalar.comp Φ = quotientProj D₁ ∧
        fromScalar.toMonoidHom.ker ≤ ρ.ker ∧
        ∀ y : ρ.ker, fromScalar y.val = 1 ↔ red y = 1 := by
  intro E instTopology ρ A red Φ hΦ hMark D₁ D₂ hD₁ hD₂
  let : DiscreteTopology E := ⟨rfl⟩
  let Q : ℕ+ := ⟨p ^ depth, pow_pos (Fact.out : p.Prime).pos depth⟩
  let N := ρ.ker
  let : (closedPowerCommutator (p ^ depth) X).Normal :=
    closedPowerCommutator_normal (p ^ depth) X
  obtain ⟨B, hB⟩ := exists_integralScalarTargetFirstLayerEquiv
    p f n depth hf g β a b J hp hM k hJ χ hχσ hχτ hβ q α hα eC Φ hΦ hMark
  let ΦX (x : X) : N :=
    ⟨Φ x.val, (hMark x.val).trans (quotientProj_eq_one_iff.mpr x.property)⟩
  have hDle : D₁.toSubgroup ≤ X := by
    rw [hD₁]
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hFirst (x : X) : quotientProj D₁ x.val = 1 ↔ red (ΦX x) = 1 := by
    rw [← hB x, quotientProj_eq_one_iff, ← map_one B, B.apply_eq_iff_eq]
    change x.val ∈ D₁.toSubgroup ↔
      x ∈ (powerCommutatorQuotientMk (p ^ depth) X).ker
    rw [ker_powerCommutatorQuotientMk, hD₁]
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact (Subtype.ext hxy : y = x) ▸ hy
    · exact fun hx => ⟨x, hx, rfl⟩
  have hker : Φ.toMonoidHom.ker ≤ (quotientProj D₁).toMonoidHom.ker := by
    intro x hx
    have hx' : Φ x = 1 := hx
    have hxX : x ∈ X := by
      change π x ∈ J.toSubgroup
      exact (quotientProj_eq_one_iff (U := J)).mp
        ((hMark x).symm.trans (by rw [hx', map_one]))
    apply (hFirst ⟨x, hxX⟩).2
    have h1 : ΦX ⟨x, hxX⟩ = 1 := Subtype.ext hx'
    rw [h1, map_one]
  let bottom := Φ.toMonoidHom.liftOfSurjective hΦ
    ⟨(quotientProj D₁).toMonoidHom, hker⟩
  let fromScalar : E →ₜ* GX ⧸ D₁.toSubgroup :=
    ⟨bottom, continuous_of_discreteTopology⟩
  have hFrom (x : GX) : fromScalar (Φ x) = quotientProj D₁ x :=
    DFunLike.congr_fun (Φ.toMonoidHom.liftOfRightInverse_comp (Function.surjInv hΦ)
      (Function.rightInverse_surjInv hΦ) ⟨(quotientProj D₁).toMonoidHom, hker⟩) x
  have hBottom : Function.Surjective fromScalar := by
    intro z
    obtain ⟨x, rfl⟩ := quotientProj_surjective D₁ z
    exact ⟨Φ x, hFrom x⟩
  have hX : (X).map Φ.toMonoidHom = N := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hMark x).trans (quotientProj_eq_one_iff.mpr hx)
    · intro hy
      obtain ⟨x, rfl⟩ := hΦ y
      exact ⟨x, (quotientProj_eq_one_iff (U := J)).mp
        ((hMark x).symm.trans hy), rfl⟩
  obtain ⟨_, hComm, hExponent, _⟩ :=
    Model.scalarTargetReduction_properties_of_action Q (Fin n × Δ) q α hα eC
  obtain ⟨toScalar, hTop, hTo⟩ := LowerQCentral.exists_ambientClosedTermDescent_to_scalar
    (p ^ depth) (markedPreimage π J) D₂ Φ hΦ N hX hComm hExponent hD₂
  refine ⟨toScalar, fromScalar, hTop, hBottom, hTo,
    ContinuousMonoidHom.ext hFrom, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := hΦ y
    change fromScalar (Φ x) = 1 at hy
    rw [hFrom] at hy
    exact (hMark x).trans
      (quotientProj_eq_one_iff.mpr (hDle (quotientProj_eq_one_iff.mp hy)))
  · intro y
    obtain ⟨x, hx⟩ := hΦ y.val
    have hxX : x ∈ X := by
      change π x ∈ J.toSubgroup
      exact (quotientProj_eq_one_iff (U := J)).mp
        ((hMark x).symm.trans ((congrArg ρ hx).trans y.property))
    have hxY : ΦX ⟨x, hxX⟩ = y := Subtype.ext hx
    rw [← hxY]
    change fromScalar (Φ x) = 1 ↔ red (ΦX ⟨x, hxX⟩) = 1
    rw [hFrom]
    exact hFirst ⟨x, hxX⟩

end JannsenWingberg.FiniteExtensionModel
