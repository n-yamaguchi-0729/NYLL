/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.ScalarTargetReduction
public import Nyll.JannsenWingberg.Lifting.CofinalRecognition
public import Nyll.JannsenWingberg.Lifting.FirstLayerDuality

/-! # The actual model first coordinates and their tame marks -/

public section
noncomputable section

namespace JannsenWingberg.Model

open ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientFinite quotientProj quotientProj_eq_one_iff)

attribute [local instance] regularPrimeSquareModule

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)

local notation "T" => TamePresentation.Carrier p
local notation "R₂" => ZMod (p ^ 2)

variable (J : OpenNormalSubgroup (TamePresentation.Carrier p)) {S : Type*} [Group S]

local notation "Δ" => T ⧸ J.toSubgroup
local notation "X" => (markedPreimage (tameProjection p h) J : Subgroup (Carrier p h))

/-- Restrict the model scalar quotient to the tame preimage and reduce its two scalar lines. -/
@[expose] def markedScalarFirstMap
    (q : S →* Δ) (β : Δ →* R₂ˣ) (eC : Multiplicative R₂ ≃* q.ker)
    [TopologicalSpace (ScalarRegularTarget p q β)] [DiscreteTopology (ScalarRegularTarget p q β)]
    (Φ : Carrier p h →ₜ* ScalarRegularTarget p q β)
    (hΦ : ∀ x : Carrier p h, q (Φ x).right = quotientProj J (tameProjection p h x)) :
    X →ₜ* ScalarFirstCoordinates p Δ :=
  letI : Finite Δ := quotientFinite J
  let W := (scalarRegularTargetProjection p q β).ker
  let f : X →ₜ* W :=
    ⟨(Φ.toMonoidHom.comp (Subgroup.subtype X)).codRestrict W (fun x =>
      (hΦ x.val).trans (quotientProj_eq_one_iff.mpr x.property)),
      (Φ.continuous_toFun.comp continuous_subtypeVal).subtype_mk _⟩
  (⟨scalarTargetReduction p q β eC, continuous_of_discreteTopology⟩ :
    W →ₜ* ScalarFirstCoordinates p Δ).comp f

/-- The restriction is coordinate reduction on the image of the original model element. -/
theorem markedScalarFirstMap_apply
    (q : S →* Δ) (β : Δ →* R₂ˣ) (eC : Multiplicative R₂ ≃* q.ker)
    [TopologicalSpace (ScalarRegularTarget p q β)] [DiscreteTopology (ScalarRegularTarget p q β)]
    (Φ : Carrier p h →ₜ* ScalarRegularTarget p q β)
    (hΦ : ∀ x : Carrier p h, q (Φ x).right = quotientProj J (tameProjection p h x)) (x : X) :
    markedScalarFirstMap p h J q β eC Φ hΦ x = scalarTargetReduction p q β eC
      ⟨Φ x.val, (hΦ x.val).trans (quotientProj_eq_one_iff.mpr x.property)⟩ := rfl

/-- The surjective model scalar quotient gives all first coordinates on the tame preimage. -/
theorem markedScalarFirstMap_surjective
    (q : S →* Δ) (β : Δ →* R₂ˣ) (eC : Multiplicative R₂ ≃* q.ker)
    [TopologicalSpace (ScalarRegularTarget p q β)] [DiscreteTopology (ScalarRegularTarget p q β)]
    (Φ : Carrier p h →ₜ* ScalarRegularTarget p q β)
    (hΦ : ∀ x : Carrier p h, q (Φ x).right = quotientProj J (tameProjection p h x))
    (hSurj : Function.Surjective Φ) :
    Function.Surjective (markedScalarFirstMap p h J q β eC Φ hΦ) := by
  intro v
  obtain ⟨y, hy⟩ := (scalarTargetReduction_properties p q β eC).1 v
  obtain ⟨x, hx⟩ := hSurj y.val
  let ρ := scalarRegularTargetProjection p q β
  have hxX : x ∈ X := (quotientProj_eq_one_iff (U := J)).mp
    ((hΦ x).symm.trans ((congrArg ρ hx).trans y.property))
  refine ⟨⟨x, hxX⟩, ?_⟩
  rw [markedScalarFirstMap_apply]
  exact (congrArg (scalarTargetReduction p q β eC) (Subtype.ext hx)).trans hy

/-- The regular model coordinates transform by right translation by the marked tame element. -/
theorem markedScalarFirstMap_regular_conj
    (q : S →* Δ) (β : Δ →* R₂ˣ) (eC : Multiplicative R₂ ≃* q.ker)
    [TopologicalSpace (ScalarRegularTarget p q β)] [DiscreteTopology (ScalarRegularTarget p q β)]
    (Φ : Carrier p h →ₜ* ScalarRegularTarget p q β) (η : T →* S)
    (hΦ : ∀ x : Carrier p h, q (Φ x).right = quotientProj J (tameProjection p h x))
    (hSec : ∀ t : T, Φ (tameSection p h t) = SemidirectProduct.inr (η t))
    (hη : ∀ t, q (η t) = quotientProj J t) (t : T) (x : X) (i : Δ) :
    ((markedScalarFirstMap p h J q β eC Φ hΦ)
      (MulAut.conjNormal (tameSection p h t) x)).2.toAdd.2 i =
      ((markedScalarFirstMap p h J q β eC Φ hΦ) x).2.toAdd.2 (i * quotientProj J t) := by
  let W := (scalarRegularTargetProjection p q β).ker
  let f (x : X) : W := ⟨Φ x.val, (hΦ x.val).trans (quotientProj_eq_one_iff.mpr x.property)⟩
  have hConj : f (MulAut.conjNormal (tameSection p h t) x) =
      MulAut.conjNormal (SemidirectProduct.inr (η t)) (f x) := by
    apply Subtype.ext
    change Φ (tameSection p h t * x.val * (tameSection p h t)⁻¹) = _
    rw [map_mul, map_mul, map_inv, hSec]
    rfl
  rw [markedScalarFirstMap_apply, markedScalarFirstMap_apply]
  change (scalarTargetReduction p q β eC
    (f (MulAut.conjNormal (tameSection p h t) x))).2.toAdd.2 i =
    (scalarTargetReduction p q β eC (f x)).2.toAdd.2 (i * quotientProj J t)
  rw [hConj, ← hη]
  exact congrArg (fun a => a.2.toAdd.2 i) (scalarRegularKernelEquiv_tame_conj p q β (η t) (f x))

/-- The marked Frobenius of the model reduces to one in the unramified
coordinate and zero in the wild coordinates. -/
theorem markedScalarFirstMap_frobenius
    (q : S →* Δ) (β : Δ →* R₂ˣ) (eC : Multiplicative R₂ ≃* q.ker)
    [TopologicalSpace (ScalarRegularTarget p q β)] [DiscreteTopology (ScalarRegularTarget p q β)]
    (Φ : Carrier p h →ₜ* ScalarRegularTarget p q β) (η : T →* S)
    (hΦ : ∀ x : Carrier p h, q (Φ x).right = quotientProj J (tameProjection p h x))
    (hSec : ∀ t : T, Φ (tameSection p h t) = SemidirectProduct.inr (η t)) (a : J.toSubgroup)
    (heC : (eC (Multiplicative.ofAdd 1)).val = η a.val) :
    let x : X := ⟨tameSection p h a.val, by
      change tameProjection p h (tameSection p h a.val) ∈ J.toSubgroup
      rw [show tameProjection p h (tameSection p h a.val) = a.val from
        DFunLike.congr_fun (tameProjection_comp_tameSection p h) a.val]
      exact a.property⟩
    markedScalarFirstMap p h J q β eC Φ hΦ x = (Multiplicative.ofAdd 1, 1) := by
  intro x
  let ρ := scalarRegularTargetProjection p q β
  let c := eC (Multiplicative.ofAdd 1)
  let y : ρ.ker := ⟨SemidirectProduct.inr c.val, c.property⟩
  have hy : (⟨Φ x.val, (hΦ x.val).trans (quotientProj_eq_one_iff.mpr x.property)⟩ : ρ.ker) = y := by
    apply Subtype.ext
    change Φ (tameSection p h a.val) = _
    rw [hSec, ← heC]
  have hCoord : scalarTargetKernelCoordinates p q β eC y = (Multiplicative.ofAdd 1, 1) := by
    apply Prod.ext
    · exact eC.symm_apply_apply _
    · rfl
  rw [markedScalarFirstMap_apply, hy]
  change scalarCoordinateReduction p Δ (scalarTargetKernelCoordinates p q β eC y) = _
  rw [hCoord]
  apply Prod.ext
  · change Multiplicative.ofAdd (modPSquareReduction p 1) = Multiplicative.ofAdd 1
    rw [map_one]
  · apply Multiplicative.toAdd.injective
    exact Prod.ext (map_zero (modPSquareReduction p)) rfl

end JannsenWingberg.Model


namespace JannsenWingberg.FiniteExtensionModel

open ClassFieldTower.ProP
open ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_eq_one_iff)

attribute [local instance] continuousH1ZModModule Classical.propDecidable

variable (p : ℕ) [Fact p.Prime] (f n depth : ℕ) (hf : 0 < f)
variable (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f)))

local notation "T" => TamePresentation.Carrier (p ^ f)
local notation "Δ" => T ⧸ J.toSubgroup
local notation "I" => Fin n × Δ
local notation "R" => ZMod (p ^ depth)
local notation "R₂" => ZMod ((p ^ depth) ^ 2)
local notation "π" => tameProjection p f n depth g β a b hf
local notation "sectionT" => tameSection p f n depth g β a b
local notation "X" => (markedPreimage π J : Subgroup (Carrier p f n depth g β a b))
local notation "H" => ContinuousH1ZMod (p := p ^ depth) (G := X)

/-- Restriction and reduction of the original full scalar quotient give its
actual first-coordinate map. Pullback of every linear functional is computed
in the same marked character chart: the two scalar lines retain their marks,
and the regular basis carries the inverse tame index forced by right translation. -/
theorem exists_integral_markedScalarFirstMap [Finite Δ]
    (reps : Δ → T) (hReps : Function.RightInverse reps (quotientProj J))
    {S : Type*} [Group S] (q : S →* Δ) (χ₂ : Δ →* R₂ˣ)
    (α : S →* MulAut (Multiplicative (Model.ScalarRegularCoefficients (p ^ depth) I)))
    (hα : ∀ t, q t = 1 → α t = 1)
    (hAction : ∀ (t : S) (v : Multiplicative (Model.ScalarRegularCoefficients (p ^ depth) I)),
      (α t v).toAdd = ((χ₂ (q t) : R₂) * v.toAdd.1,
        fun j : I => v.toAdd.2 (j.1, j.2 * q t)))
    (eC : Multiplicative R₂ ≃* q.ker)
    (u : X) (x : Fin (n + 1) → X)
    (E : H ≃ₗ[R] (R × R × (Fin n → Δ → R)))
    (hEval : ∀ c, E c = (c (Additive.ofMul u), c (Additive.ofMul (x 0)),
      fun i δ => c (Additive.ofMul
        (MulAut.conjNormal (sectionT (reps δ)) (x i.succ))))) :
    let Target := Multiplicative (Model.ScalarRegularCoefficients (p ^ depth) I) ⋊[α] S
    let : TopologicalSpace Target := ⊥
    let ρ := q.comp (SemidirectProduct.rightHom : Target →* S)
    let A := (semidirectKernelEquiv q α hα).trans
      (eC.symm.prodCongr (MulEquiv.refl _))
    let red := (Model.scalarCoordinateReduction (p ^ depth) I).comp A.toMonoidHom
    ∀ (Φ : Carrier p f n depth g β a b →ₜ* Target) (_ : Function.Surjective Φ)
      (hMark : ∀ z, ρ (Φ z) = quotientProj J (π z))
      (η : T →* S),
      (∀ t, Φ (sectionT t) = SemidirectProduct.inr (η t)) →
      (∀ t, q (η t) = quotientProj J t) →
      Φ u.val = SemidirectProduct.inr (eC (Multiplicative.ofAdd 1)).val →
      Φ (x 0).val = SemidirectProduct.inl (Multiplicative.ofAdd ((1 : R₂), 0)) →
      (∀ i : Fin n, Φ (x i.succ).val =
        SemidirectProduct.inl (Multiplicative.ofAdd ((0 : R₂), Pi.single (i, 1) 1))) →
      ∃ r₀ : X →ₜ* Model.ScalarFirstCoordinates (p ^ depth) I,
        Function.Surjective r₀ ∧
        (∀ z : X, r₀ z = red ⟨Φ z.val,
          (hMark z.val).trans (quotientProj_eq_one_iff.mpr z.property)⟩) ∧
        (∀ l : Module.Dual R (R × R × (I → R)),
          E (Model.scalarFirstLayerCharacter (p ^ depth) r₀ l) =
            (l (1, 0, 0), l (0, 1, 0),
              fun i δ => l (0, 0, Pi.single (i, δ⁻¹) 1))) ∧
        (∀ z : X, ((r₀ z).1.toAdd, (r₀ z).2.toAdd.1) =
          (E.symm (1, 0, 0) (Additive.ofMul z),
            E.symm (0, 1, 0) (Additive.ofMul z))) ∧
        (∀ (t : T) (z : X) (j : I),
          (r₀ (MulAut.conjNormal (sectionT t) z)).2.toAdd.2 j =
            (r₀ z).2.toAdd.2 (j.1, j.2 * quotientProj J t)) ∧
        r₀ u = (Multiplicative.ofAdd 1, 1) := by
  classical
  intro Target instTopology ρ A red Φ hΦ hMark η hSec hη hU hX₀ hXi
  let : DiscreteTopology Target := ⟨rfl⟩
  let Q : ℕ+ := ⟨p ^ depth, pow_pos (Fact.out : p.Prime).pos depth⟩
  let φ : X →ₜ* ρ.ker :=
    ⟨(Φ.toMonoidHom.comp (Subgroup.subtype X)).codRestrict ρ.ker (fun z =>
      (hMark z.val).trans (quotientProj_eq_one_iff.mpr z.property)),
      (Φ.continuous_toFun.comp continuous_subtypeVal).subtype_mk _⟩
  let r₀ : X →ₜ* Model.ScalarFirstCoordinates (p ^ depth) I :=
    (⟨red, continuous_of_discreteTopology⟩ :
      ρ.ker →ₜ* Model.ScalarFirstCoordinates (p ^ depth) I).comp φ
  have hr₀ (z : X) : r₀ z = red ⟨Φ z.val,
      (hMark z.val).trans (quotientProj_eq_one_iff.mpr z.property)⟩ := rfl
  have hRed : Function.Surjective red :=
    (Model.scalarTargetReduction_properties_of_action Q I q α hα eC).1
  have hSurj : Function.Surjective r₀ := by
    intro v
    obtain ⟨z, hz⟩ := hRed v
    obtain ⟨w, hw⟩ := hΦ z.val
    have hwX : w ∈ X := (quotientProj_eq_one_iff (U := J)).mp
      ((hMark w).symm.trans ((congrArg ρ hw).trans z.property))
    refine ⟨⟨w, hwX⟩, ?_⟩
    exact (congrArg red (Subtype.ext hw)).trans hz
  have hInl (z : X) (v : R₂ × (I → R))
      (hz : Φ z.val = SemidirectProduct.inl (Multiplicative.ofAdd v)) :
      Model.scalarFirstAdditiveCoordinates (p ^ depth) (r₀ z) =
        (0, integralSquareReduction Q v.1, v.2) := by
    have hRight : (⟨(Φ z.val).right, (φ z).property⟩ : q.ker) = 1 :=
      Subtype.ext (congrArg (SemidirectProduct.right : Target → S) hz)
    have hA : A (φ z) = (1, Multiplicative.ofAdd v) := by
      apply Prod.ext
      · change eC.symm ⟨(Φ z.val).right, (φ z).property⟩ = 1
        rw [hRight, map_one]
      · exact congrArg (SemidirectProduct.left : Target →
          Multiplicative (R₂ × (I → R))) hz
    change Model.scalarFirstAdditiveCoordinates (p ^ depth)
      (Model.scalarCoordinateReduction (p ^ depth) I (A (φ z))) = _
    rw [hA]
    change (integralSquareReduction Q 0, integralSquareReduction Q v.1, v.2) = _
    exact Prod.ext (map_zero (integralSquareReduction Q)) rfl
  have hUCoordinates : Model.scalarFirstAdditiveCoordinates (p ^ depth) (r₀ u) =
      (1, 0, 0) := by
    have hRight : (⟨(Φ u.val).right, (φ u).property⟩ : q.ker) =
        eC (Multiplicative.ofAdd 1) :=
      Subtype.ext (congrArg (SemidirectProduct.right : Target → S) hU)
    have hA : A (φ u) = (Multiplicative.ofAdd 1, 1) := by
      apply Prod.ext
      · change eC.symm ⟨(Φ u.val).right, (φ u).property⟩ = Multiplicative.ofAdd 1
        rw [hRight, eC.symm_apply_apply]
      · exact congrArg (SemidirectProduct.left : Target →
          Multiplicative (R₂ × (I → R))) hU
    change Model.scalarFirstAdditiveCoordinates (p ^ depth)
      (Model.scalarCoordinateReduction (p ^ depth) I (A (φ u))) = _
    rw [hA]
    change (integralSquareReduction Q 1, integralSquareReduction Q 0, (0 : I → R)) = _
    exact Prod.ext (map_one (integralSquareReduction Q))
      (Prod.ext (map_zero (integralSquareReduction Q)) rfl)
  have hX₀Coordinates : Model.scalarFirstAdditiveCoordinates (p ^ depth) (r₀ (x 0)) =
      (0, 1, 0) := by
    exact (hInl (x 0) (1, 0) hX₀).trans
      (Prod.ext rfl (Prod.ext (map_one (integralSquareReduction Q)) rfl))
  have hConj (i : Fin n) (δ : Δ) :
      Φ (MulAut.conjNormal (sectionT (reps δ)) (x i.succ)).val =
        SemidirectProduct.inl
          (Multiplicative.ofAdd ((0 : R₂), Pi.single (i, δ⁻¹) 1)) := by
    change Φ (sectionT (reps δ) * (x i.succ).val * (sectionT (reps δ))⁻¹) = _
    rw [map_mul, map_mul, map_inv, hSec, hXi, ← map_inv, ← SemidirectProduct.inl_aut]
    apply congrArg (SemidirectProduct.inl : Multiplicative (R₂ × (I → R)) →* Target)
    apply Multiplicative.toAdd.injective
    rw [hAction, hη, hReps]
    apply Prod.ext
    · change (χ₂ δ : R₂) * 0 = 0
      exact mul_zero _
    · funext j
      change Pi.single (M := fun _ : I => R) (i, 1) 1 (j.1, j.2 * δ) =
        Pi.single (M := fun _ : I => R) (i, δ⁻¹) 1 j
      by_cases hj : j = (i, δ⁻¹)
      · subst j
        rw [inv_mul_cancel, Pi.single_eq_same, Pi.single_eq_same]
      · have hne : (j.1, j.2 * δ) ≠ (i, 1) := by
          intro h
          have hi := congrArg (fun z : I => z.1) h
          have hδ := congrArg (fun z : I => z.2) h
          exact hj (Prod.ext hi (mul_eq_one_iff_eq_inv.mp hδ))
        rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hj]
  have hRegularCoordinates (i : Fin n) (δ : Δ) :
      Model.scalarFirstAdditiveCoordinates (p ^ depth)
        (r₀ (MulAut.conjNormal (sectionT (reps δ)) (x i.succ))) =
          (0, 0, Pi.single (i, δ⁻¹) 1) := by
    exact (hInl (MulAut.conjNormal (sectionT (reps δ)) (x i.succ))
      (0, Pi.single (i, δ⁻¹) 1) (hConj i δ)).trans
        (Prod.ext rfl (Prod.ext (map_zero (integralSquareReduction Q)) rfl))
  have hRegular (t : T) (z : X) (j : I) :
      (r₀ (MulAut.conjNormal (sectionT t) z)).2.toAdd.2 j =
        (r₀ z).2.toAdd.2 (j.1, j.2 * quotientProj J t) := by
    have hLeft : (Φ (MulAut.conjNormal (sectionT t) z).val).left =
        α (η t) (Φ z.val).left := by
      change (Φ (sectionT t * z.val * (sectionT t)⁻¹)).left = _
      rw [map_mul, map_mul, map_inv, hSec]
      change (1 * α (η t) (Φ z.val).left) *
        α ((η t) * (Φ z.val).right) (α ((η t)⁻¹) 1⁻¹) = _
      rw [inv_one, map_one, map_one, one_mul, mul_one]
    change (Φ (MulAut.conjNormal (sectionT t) z).val).left.toAdd.2 j =
      (Φ z.val).left.toAdd.2 (j.1, j.2 * quotientProj J t)
    rw [hLeft, hAction, hη]
  have hPull (l : Module.Dual R (R × R × (I → R))) :
      E (Model.scalarFirstLayerCharacter (p ^ depth) r₀ l) =
        (l (1, 0, 0), l (0, 1, 0), fun i δ => l (0, 0, Pi.single (i, δ⁻¹) 1)) := by
    rw [hEval]
    apply Prod.ext
    · exact (Model.scalarFirstLayerCharacter_apply (p ^ depth) r₀ l u).trans
        (congrArg l hUCoordinates)
    · apply Prod.ext
      · exact (Model.scalarFirstLayerCharacter_apply (p ^ depth) r₀ l (x 0)).trans
          (congrArg l hX₀Coordinates)
      · funext i δ
        exact (Model.scalarFirstLayerCharacter_apply (p ^ depth) r₀ l
          (MulAut.conjNormal (sectionT (reps δ)) (x i.succ))).trans
            (congrArg l (hRegularCoordinates i δ))
  let lν : Module.Dual R (R × R × (I → R)) := LinearMap.fst R R (R × (I → R))
  let lw : Module.Dual R (R × R × (I → R)) :=
    (LinearMap.fst R R (I → R)).comp (LinearMap.snd R R (R × (I → R)))
  have hν : Model.scalarFirstLayerCharacter (p ^ depth) r₀ lν = E.symm (1, 0, 0) := by
    exact E.toEquiv.eq_symm_apply.mpr (hPull lν)
  have hw : Model.scalarFirstLayerCharacter (p ^ depth) r₀ lw = E.symm (0, 1, 0) := by
    exact E.toEquiv.eq_symm_apply.mpr (hPull lw)
  refine ⟨r₀, hSurj, hr₀, hPull, (fun z => ?_), hRegular, hUCoordinates⟩
  apply Prod.ext
  · exact (Model.scalarFirstLayerCharacter_apply (p ^ depth) r₀ lν z).symm.trans
      (congrArg (fun c : H => c (Additive.ofMul z)) hν)
  · exact (Model.scalarFirstLayerCharacter_apply (p ^ depth) r₀ lw z).symm.trans
      (congrArg (fun c : H => c (Additive.ofMul z)) hw)

end JannsenWingberg.FiniteExtensionModel
