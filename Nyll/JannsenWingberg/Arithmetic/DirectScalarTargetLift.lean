/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.MarkedEvaluationCharacter
public import Nyll.JannsenWingberg.Arithmetic.MarkedTameReduction
public import Nyll.JannsenWingberg.Lifting.DirectMarkedScalarLift
public import Nyll.JannsenWingberg.Lifting.ScalarTargetReduction
public import Nyll.JannsenWingberg.Cohomology.IntegralSquareCoefficients

/-! # The arithmetic lift to the concrete marked model scalar target -/

public section

noncomputable section

namespace JannsenWingberg.Arithmetic

open ClassFieldTower.ProP ClassFormation Model ProCGroups ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientFinite quotientProj quotientProj_eq_one_iff)

attribute [local instance] Model.regularPrimeSquareModule

variable (p : ℕ) [Fact p.Prime]

local notation "Gp" => Gal(SeparableClosure ℚ_[p]/ℚ_[p])
local notation "T" => TamePresentation.Carrier p
local notation "R₂" => ZMod (p ^ 2)
local notation "R₁" => ZMod p
local notation "Γ[" π "," J "]" => (markedPreimage π J : Subgroup Gp)
local notation "P[" π "]" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π)

local instance : IsTopologicalGroup Gp :=
  inferInstanceAs (IsTopologicalGroup
    (InfiniteGalois.profiniteGalGrp ℚ_[p] (SeparableClosure ℚ_[p])))

/-- Original wild inertia lies in every marked tame preimage. -/
@[expose] def wildInMarked (q : ℕ) {G : Type*} [Group G] [TopologicalSpace G]
    (π : G →ₜ* TamePresentation.Carrier q)
    (J : OpenNormalSubgroup (TamePresentation.Carrier q)) :
    π.toMonoidHom.ker →ₜ* (markedPreimage π J : Subgroup G) :=
  ⟨Subgroup.inclusion (by
    intro g hg
    change π g ∈ J.toSubgroup
    rw [show π g = 1 from hg]
    exact J.one_mem), continuous_subtype_val.subtype_mk _⟩

/-- The first-layer comparison respects the normalized Frobenius, the reduced
prime-square scalar coordinate on wild inertia, and regular tame translation. -/
@[expose] def ScalarFirstLayerMatches
    (π : Gp →ₜ* T) (s : T →ₜ* Gp) (hs : π.comp s = ContinuousMonoidHom.id T)
    (J : OpenNormalSubgroup T) (a : J.toSubgroup)
    (z : ContinuousH1ZMod (p := p ^ 2) (G := Γ[π,J]))
    (h : Γ[π,J] →ₜ* ScalarFirstCoordinates p (T ⧸ J.toSubgroup)) : Prop :=
  Function.Surjective h ∧
    h (markedTameSectionRestriction p π s hs J a) = (Multiplicative.ofAdd 1, 1) ∧
    (∀ x : P[π], (h (wildInMarked p π J x)).1 = 1 ∧
      (h (wildInMarked p π J x)).2.toAdd.1 = modPSquareReduction p
        (z (Additive.ofMul (wildInMarked p π J x)))) ∧
    ∀ (t : T) (x : P[π]) (i : T ⧸ J.toSubgroup),
      (h (wildInMarked p π J (MulAut.conjNormal (s t) x))).2.toAdd.2 i =
        (h (wildInMarked p π J x)).2.toAdd.2 (i * quotientProj J t)

private def stageKernelMarkedEquiv (q : ℕ) {G : Type*} [Group G] [TopologicalSpace G]
    (π : G →ₜ* TamePresentation.Carrier q)
    (J : OpenNormalSubgroup (TamePresentation.Carrier q)) :
    ((quotientProj J).comp π).toMonoidHom.ker ≃ₜ* (markedPreimage π J : Subgroup G) where
  toMulEquiv := MulEquiv.subgroupCongr (by
    ext g
    change quotientProj J (π g) = 1 ↔ π g ∈ J.toSubgroup
    exact quotientProj_eq_one_iff)
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

private theorem scalarFirstCoordinates_pow_prime (q : ℕ) (Δ : Type*)
    (x : ScalarFirstCoordinates q Δ) :
    x ^ q = 1 := by
  apply Prod.ext
  · exact congrArg Multiplicative.ofAdd (ZModModule.char_nsmul_eq_zero (n := q) x.1.toAdd)
  · apply Multiplicative.toAdd.injective
    apply Prod.ext
    · exact ZModModule.char_nsmul_eq_zero (n := q) x.2.toAdd.1
    · funext i
      exact ZModModule.char_nsmul_eq_zero (n := q) (x.2.toAdd.2 i)

section Target

variable {S : Type*} [Group S] [TopologicalSpace S] [DiscreteTopology S]

/-- Apply the direct split lift to the concrete model scalar target. The two wild
coordinates are the actual prime-square character and the regular coordinate of
the given first-layer comparison. -/
theorem exists_padic_directScalarTargetLift_of_character
    (π : Gp →ₜ* T) (s : T →ₜ* Gp) (hs : π.comp s = ContinuousMonoidHom.id T)
    (J : OpenNormalSubgroup T) (f : ℕ) (d : J.toSubgroup →ₜ* ZHatMul)
    (hd : ∀ t : J.toSubgroup, zHatMulNat f (d t).toAdd = (TamePresentation.degree p t.1).toAdd)
    (a : J.toSubgroup) (ha : d a = Multiplicative.ofAdd (1 : ZHat))
    (η : T →ₜ* S) (q : S →* T ⧸ J.toSubgroup)
    (hη : ∀ t, q (η t) = quotientProj J t) (β : (T ⧸ J.toSubgroup) →* R₂ˣ)
    (eC : Multiplicative R₂ ≃* q.ker)
    (heC : (eC (Multiplicative.ofAdd 1)).1 = η a.1)
    (z : ContinuousH1ZMod (p := p ^ 2) (G := Γ[π, J]))
    (hz : ∀ (t : T) (x : Γ[π, J]), z (Additive.ofMul (MulAut.conjNormal (s t) x)) =
      (β (quotientProj J t) : R₂) * z (Additive.ofMul x))
    (h : Γ[π, J] →ₜ* ScalarFirstCoordinates p (T ⧸ J.toSubgroup))
    (hh : ScalarFirstLayerMatches p π s hs J a z h) :
    let E := ScalarRegularTarget p q β
    letI : TopologicalSpace E := ⊥
    ∃ (Φ : Gp →ₜ* E)
      (hΦ : ∀ x, scalarRegularTargetProjection p q β (Φ x) = quotientProj J (π x)),
      Function.Surjective Φ ∧ (∀ t, Φ (s t) = SemidirectProduct.inr (η t)) ∧
      ∀ x : Γ[π, J], scalarTargetReduction p q β eC
        ⟨Φ x.1, (hΦ x.1).trans (quotientProj_eq_one_iff.mpr x.2)⟩ = h x := by
  let Δ := T ⧸ J.toSubgroup
  let κ := quotientProj J
  let : Finite Δ := quotientFinite J
  let B := ScalarRegularCoefficients p Δ
  let V := ScalarFirstCoordinates p Δ
  let E := ScalarRegularTarget p q β
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  let : IsTopologicalGroup E := isTopologicalGroup_of_discreteTopology
  let ρ : E →ₜ* Δ := ⟨scalarRegularTargetProjection p q β, continuous_of_discreteTopology⟩
  let N := ρ.toMonoidHom.ker
  let r : N →ₜ* V := ⟨scalarTargetReduction p q β eC, continuous_of_discreteTopology⟩
  let ι : T →ₜ* E := ⟨SemidirectProduct.inr.comp η.toMonoidHom,
    (continuous_of_discreteTopology (f := SemidirectProduct.inr)).comp η.continuous_toFun⟩
  have hι' (t : T) : ρ (ι t) = κ t := hη t
  have hι : ρ.comp ι = κ := ContinuousMonoidHom.ext hι'
  let w := wildInMarked p π J
  let α (x : P[π]) : B := (z (Additive.ofMul (w x)), (h (w x)).2.toAdd.2)
  let W : P[π] →* Multiplicative B :=
    { toFun := fun x => Multiplicative.ofAdd (α x)
      map_one' := by
        apply Multiplicative.toAdd.injective
        change (z (Additive.ofMul (w 1)), (h (w 1)).2.toAdd.2) = (0, 0)
        rw [map_one w, map_one h]
        apply Prod.ext
        · exact map_zero z
        · rfl
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective
        apply Prod.ext
        · change z (Additive.ofMul (w (x * y))) =
            z (Additive.ofMul (w x)) + z (Additive.ofMul (w y))
          rw [map_mul w]
          exact map_add z (Additive.ofMul (w x)) (Additive.ofMul (w y))
        · change (h (w (x * y))).2.toAdd.2 = (h (w x)).2.toAdd.2 + (h (w y)).2.toAdd.2
          rw [map_mul w, map_mul h]
          rfl }
  let into : Multiplicative B →* E := SemidirectProduct.inl
  have hW : Continuous W := by
    let : DiscreteTopology V := inferInstanceAs (DiscreteTopology (R₁ × (R₁ × (Δ → R₁))))
    change Continuous α
    exact (z.continuous_toFun.comp w.continuous_toFun).prodMk
      ((continuous_of_discreteTopology (f := fun v : V => v.2.toAdd.2)).comp
        (h.continuous_toFun.comp w.continuous_toFun))
  let u : P[π] →ₜ* N :=
    ⟨(into.comp W).codRestrict N (fun x => by
      change q (into (W x)).right = 1
      rw [show (into (W x)).right = 1 from rfl, map_one]),
      ((continuous_of_discreteTopology (f := into)).comp hW).subtype_mk _⟩
  have hEquiv (t : T) (x : P[π]) :
      u (MulAut.conjNormal (s t) x) = MulAut.conjNormal (ι t) (u x) := by
    apply Subtype.ext
    change into (W (MulAut.conjNormal (s t) x)) =
      SemidirectProduct.inr (η t) * into (W x) * (SemidirectProduct.inr (η t))⁻¹
    rw [← map_inv, ← SemidirectProduct.inl_aut]
    apply congrArg into
    apply Multiplicative.toAdd.injective
    apply Prod.ext
    · have hw : w (MulAut.conjNormal (s t) x) = MulAut.conjNormal (s t) (w x) := Subtype.ext rfl
      change z (Additive.ofMul (w (MulAut.conjNormal (s t) x))) =
        (β (q (η t)) : R₂) * z (Additive.ofMul (w x))
      rw [hw, hη]
      exact hz t (w x)
    · funext i
      change (h (w (MulAut.conjNormal (s t) x))).2.toAdd.2 i =
        (h (w x)).2.toAdd.2 (i * q (η t))
      rw [hη]
      exact hh.2.2.2 t x i
  let C := (κ.comp π).toMonoidHom.ker
  let A : C ≃ₜ* Γ[π, J] := stageKernelMarkedEquiv p π J
  let H := h.comp (ContinuousMonoidHom.toContinuousMonoidHom A)
  have hH : Function.Surjective H := hh.1.comp A.surjective
  have hWild (x : P[π]) : r (u x) = h (w x) := by
    have hCoord : (scalarTargetKernelCoordinates p q β eC) (u x) = (1, W x) := by
      apply Prod.ext
      · change eC.symm (1 : q.ker) = 1
        exact map_one eC.symm
      · rfl
    change scalarCoordinateReduction p Δ ((scalarTargetKernelCoordinates p q β eC) (u x)) = h (w x)
    rw [hCoord]
    apply Prod.ext
    · change Multiplicative.ofAdd (modPSquareReduction p 0) = (h (w x)).1
      rw [map_zero]
      exact (hh.2.2.1 x).1.symm
    · apply Multiplicative.toAdd.injective
      exact Prod.ext (hh.2.2.1 x).2.symm rfl
  let ιJ : J.toSubgroup →ₜ* N :=
    ⟨(ι.toMonoidHom.comp J.toSubgroup.subtype).codRestrict N (fun t =>
      (hι' t.1).trans (quotientProj_eq_one_iff.mpr t.2)),
      (ι.continuous_toFun.comp continuous_subtype_val).subtype_mk _⟩
  let χ := r.comp ιJ
  let ψ := h.comp (markedTameSectionRestriction p π s hs J)
  have ePoint : (scalarTargetKernelCoordinates p q β eC) (ιJ a) = (Multiplicative.ofAdd 1, 1) := by
    apply Prod.ext
    · let c : q.ker := ⟨η a.1, (hη a.1).trans (quotientProj_eq_one_iff.mpr a.2)⟩
      change eC.symm c = Multiplicative.ofAdd 1
      exact (congrArg eC.symm (Subtype.ext heC.symm)).trans (eC.symm_apply_apply _)
    · rfl
  have hTamePoint : χ a = ψ a := by
    change scalarCoordinateReduction p Δ ((scalarTargetKernelCoordinates p q β eC) (ιJ a)) =
      h (markedTameSectionRestriction p π s hs J a)
    rw [ePoint, hh.2.1]
    apply Prod.ext
    · change Multiplicative.ofAdd (modPSquareReduction p 1) = Multiplicative.ofAdd 1
      rw [map_one]
    · apply Multiplicative.toAdd.injective
      exact Prod.ext (map_zero (modPSquareReduction p)) rfl
  have hTame : χ = ψ := tamePowerCharacters_eq_of_frobenius p f 1 J.toOpenSubgroup d hd a ha
    (fun v => by rw [pow_one]; exact scalarFirstCoordinates_pow_prime p Δ v) χ ψ hTamePoint
  obtain ⟨_, hComm, hExponent, hPowers⟩ := scalarTargetReduction_properties p q β eC
  obtain ⟨Φ, hOver, hSurj, hSec, hRed⟩ := exists_surjective_directMarkedScalarLift p π s hs
    κ (OpenNormalSubgroup.quotientProj_surjective J) ρ ι hι u hEquiv r hComm hExponent hPowers H hH
    (fun x => hWild x) (fun t => DFunLike.congr_fun hTame (⟨t.1, quotientProj_eq_one_iff.mp t.2⟩ :
      J.toSubgroup))
  have hΦ (x : Gp) : scalarRegularTargetProjection p q β (Φ x) = κ (π x) :=
    DFunLike.congr_fun hOver x
  refine ⟨Φ, hΦ, hSurj, hSec, ?_⟩
  intro x
  have hr := hRed (A.symm x)
  change _ = h (A (A.symm x)) at hr
  rw [A.apply_symm_apply] at hr
  exact hr

end Target

section FullTarget

variable (f n depth : ℕ)
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {S : Type*} [Group S] [TopologicalSpace S] [DiscreteTopology S]

local notation "Tq" => TamePresentation.Carrier (p ^ f)
local notation "Qn" => p ^ depth
local notation "R" => ZMod Qn
local notation "R₂q" => ZMod (Qn ^ 2)
local notation "Γq[" π "," J "]" => (markedPreimage π J : Subgroup G)

/-- The original split group maps onto the full scalar target at coefficient
`p^depth`, with all `n` regular coordinates and the specified first-layer map.
The action, degree-cover coordinate and tame section are those of the supplied target. -/
theorem exists_full_directScalarTargetLift_of_character (hf : 0 < f)
    (π : G →ₜ* Tq) (s : Tq →ₜ* G) (hs : π.comp s = ContinuousMonoidHom.id Tq)
    (J : OpenNormalSubgroup Tq) (M : ℕ) (d : J.toSubgroup →ₜ* ZHatMul)
    (hd : ∀ t : J.toSubgroup, zHatMulNat M (d t).toAdd =
      (TamePresentation.degree (p ^ f) t.1).toAdd)
    (a : J.toSubgroup) (ha : d a = Multiplicative.ofAdd (1 : ZHat))
    (η : Tq →ₜ* S) (q : S →* Tq ⧸ J.toSubgroup)
    (hη : ∀ t, q (η t) = quotientProj J t)
    (χ₂ : (Tq ⧸ J.toSubgroup) →* R₂qˣ)
    (α : S →* MulAut (Multiplicative
      (ScalarRegularCoefficients Qn (Fin n × (Tq ⧸ J.toSubgroup)))))
    (hα : ∀ t z, (α t z).toAdd =
      ((χ₂ (q t) : R₂q) * z.toAdd.1,
        fun j : Fin n × (Tq ⧸ J.toSubgroup) => z.toAdd.2 (j.1, j.2 * q t)))
    (hαker : ∀ t, q t = 1 → α t = 1)
    (eC : Multiplicative R₂q ≃* q.ker)
    (heC : (eC (Multiplicative.ofAdd 1)).1 = η a.1)
    (z : ContinuousH1ZMod (p := Qn ^ 2) (G := Γq[π, J]))
    (hz : ∀ (t : Tq) (x : Γq[π, J]),
      z (Additive.ofMul (MulAut.conjNormal (s t) x)) =
        (χ₂ (quotientProj J t) : R₂q) * z (Additive.ofMul x))
    (h : Γq[π, J] →ₜ* ScalarFirstCoordinates Qn (Fin n × (Tq ⧸ J.toSubgroup)))
    (hh : Function.Surjective h)
    (hPoint : h (markedTameSectionRestriction (p ^ f) π s hs J a) =
      (Multiplicative.ofAdd 1, 1))
    (hWildCoords : ∀ x : π.toMonoidHom.ker,
      (h (wildInMarked (p ^ f) π J x)).1 = 1 ∧
      (h (wildInMarked (p ^ f) π J x)).2.toAdd.1 =
        integralSquareReduction ⟨Qn, pow_pos (Fact.out : p.Prime).pos depth⟩
          (z (Additive.ofMul (wildInMarked (p ^ f) π J x))))
    (hRegular : ∀ (t : Tq) (x : π.toMonoidHom.ker)
      (j : Fin n × (Tq ⧸ J.toSubgroup)),
      (h (wildInMarked (p ^ f) π J (MulAut.conjNormal (s t) x))).2.toAdd.2 j =
        (h (wildInMarked (p ^ f) π J x)).2.toAdd.2 (j.1, j.2 * quotientProj J t)) :
    let E := Multiplicative
      (ScalarRegularCoefficients Qn (Fin n × (Tq ⧸ J.toSubgroup))) ⋊[α] S
    let : TopologicalSpace E := ⊥
    let A := (semidirectKernelEquiv q α hαker).trans
      (eC.symm.prodCongr (MulEquiv.refl _))
    let r := (scalarCoordinateReduction Qn (Fin n × (Tq ⧸ J.toSubgroup))).comp A.toMonoidHom
    ∃ (Φ : G →ₜ* E) (hΦ : ∀ x, q (Φ x).right = quotientProj J (π x)),
      Function.Surjective Φ ∧ (∀ t, Φ (s t) = SemidirectProduct.inr (η t)) ∧
      ∀ x : Γq[π, J], r
        ⟨Φ x.1, (hΦ x.1).trans (quotientProj_eq_one_iff.mpr x.2)⟩ = h x := by
  intro E instTopology A r
  let Δ := Tq ⧸ J.toSubgroup
  let κ := quotientProj J
  let : Finite Δ := quotientFinite J
  let I := Fin n × Δ
  let B := ScalarRegularCoefficients Qn I
  let V := ScalarFirstCoordinates Qn I
  let : DiscreteTopology E := ⟨rfl⟩
  let : IsTopologicalGroup E := isTopologicalGroup_of_discreteTopology
  let ρ : E →ₜ* Δ :=
    ⟨q.comp SemidirectProduct.rightHom, continuous_of_discreteTopology⟩
  let N := ρ.toMonoidHom.ker
  let r₀ : N →ₜ* V := ⟨r, continuous_of_discreteTopology⟩
  let ι : Tq →ₜ* E := ⟨SemidirectProduct.inr.comp η.toMonoidHom,
    (continuous_of_discreteTopology (f := SemidirectProduct.inr)).comp η.continuous_toFun⟩
  have hι' (t : Tq) : ρ (ι t) = κ t := hη t
  have hι : ρ.comp ι = κ := ContinuousMonoidHom.ext hι'
  let w := wildInMarked (p ^ f) π J
  let v (x : π.toMonoidHom.ker) : B :=
    (z (Additive.ofMul (w x)), (h (w x)).2.toAdd.2)
  let W : π.toMonoidHom.ker →* Multiplicative B :=
    { toFun := fun x => Multiplicative.ofAdd (v x)
      map_one' := by
        apply Multiplicative.toAdd.injective
        change (z (Additive.ofMul (w 1)), (h (w 1)).2.toAdd.2) = (0, 0)
        rw [map_one w, map_one h]
        apply Prod.ext
        · exact map_zero z
        · rfl
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective
        apply Prod.ext
        · change z (Additive.ofMul (w (x * y))) =
            z (Additive.ofMul (w x)) + z (Additive.ofMul (w y))
          rw [map_mul w]
          exact map_add z (Additive.ofMul (w x)) (Additive.ofMul (w y))
        · change (h (w (x * y))).2.toAdd.2 =
            (h (w x)).2.toAdd.2 + (h (w y)).2.toAdd.2
          rw [map_mul w, map_mul h]
          rfl }
  let into : Multiplicative B →* E := SemidirectProduct.inl
  have hW : Continuous W := by
    let : DiscreteTopology V := inferInstanceAs (DiscreteTopology (R × (R × (I → R))))
    change Continuous v
    exact (z.continuous_toFun.comp w.continuous_toFun).prodMk
      ((continuous_of_discreteTopology (f := fun b : V => b.2.toAdd.2)).comp
        (h.continuous_toFun.comp w.continuous_toFun))
  let u : π.toMonoidHom.ker →ₜ* N :=
    ⟨(into.comp W).codRestrict N (fun x => by
      change q (into (W x)).right = 1
      rw [show (into (W x)).right = 1 from rfl, map_one]),
      ((continuous_of_discreteTopology (f := into)).comp hW).subtype_mk _⟩
  have hEquiv (t : Tq) (x : π.toMonoidHom.ker) :
      u (MulAut.conjNormal (s t) x) = MulAut.conjNormal (ι t) (u x) := by
    apply Subtype.ext
    change into (W (MulAut.conjNormal (s t) x)) =
      SemidirectProduct.inr (η t) * into (W x) * (SemidirectProduct.inr (η t))⁻¹
    rw [← map_inv, ← SemidirectProduct.inl_aut]
    apply congrArg into
    apply Multiplicative.toAdd.injective
    rw [hα]
    apply Prod.ext
    · have hw : w (MulAut.conjNormal (s t) x) =
          MulAut.conjNormal (s t) (w x) := Subtype.ext rfl
      change z (Additive.ofMul (w (MulAut.conjNormal (s t) x))) =
        (χ₂ (q (η t)) : R₂q) * z (Additive.ofMul (w x))
      rw [hw, hη]
      exact hz t (w x)
    · funext j
      change (h (w (MulAut.conjNormal (s t) x))).2.toAdd.2 j =
        (h (w x)).2.toAdd.2 (j.1, j.2 * q (η t))
      rw [hη]
      exact hRegular t x j
  let C := (κ.comp π).toMonoidHom.ker
  let L : C ≃ₜ* Γq[π, J] := stageKernelMarkedEquiv (p ^ f) π J
  let H := h.comp (ContinuousMonoidHom.toContinuousMonoidHom L)
  have hH : Function.Surjective H := hh.comp L.surjective
  have hWild (x : π.toMonoidHom.ker) : r₀ (u x) = h (w x) := by
    have hCoord : A (u x) = (1, W x) := by
      apply Prod.ext
      · change eC.symm (1 : q.ker) = 1
        exact map_one eC.symm
      · rfl
    change scalarCoordinateReduction Qn I (A (u x)) = h (w x)
    rw [hCoord]
    apply Prod.ext
    · change Multiplicative.ofAdd
        (integralSquareReduction ⟨Qn, pow_pos (Fact.out : p.Prime).pos depth⟩ 0) = (h (w x)).1
      rw [map_zero]
      exact (hWildCoords x).1.symm
    · apply Multiplicative.toAdd.injective
      exact Prod.ext (hWildCoords x).2.symm rfl
  let ιJ : J.toSubgroup →ₜ* N :=
    ⟨(ι.toMonoidHom.comp J.toSubgroup.subtype).codRestrict N (fun t =>
      (hι' t.1).trans (quotientProj_eq_one_iff.mpr t.2)),
      (ι.continuous_toFun.comp continuous_subtype_val).subtype_mk _⟩
  let c := r₀.comp ιJ
  let d₁ := h.comp (markedTameSectionRestriction (p ^ f) π s hs J)
  have ePoint : A (ιJ a) = (Multiplicative.ofAdd 1, 1) := by
    apply Prod.ext
    · let a₀ : q.ker := ⟨η a.1, (hη a.1).trans (quotientProj_eq_one_iff.mpr a.2)⟩
      change eC.symm a₀ = Multiplicative.ofAdd 1
      exact (congrArg eC.symm (Subtype.ext heC.symm)).trans (eC.symm_apply_apply _)
    · rfl
  have hTamePoint : c a = d₁ a := by
    change scalarCoordinateReduction Qn I (A (ιJ a)) =
      h (markedTameSectionRestriction (p ^ f) π s hs J a)
    rw [ePoint, hPoint]
    apply Prod.ext
    · change Multiplicative.ofAdd
        (integralSquareReduction ⟨Qn, pow_pos (Fact.out : p.Prime).pos depth⟩ 1) =
        Multiplicative.ofAdd 1
      rw [map_one]
    · apply Multiplicative.toAdd.injective
      exact Prod.ext
        (map_zero (integralSquareReduction ⟨Qn, pow_pos (Fact.out : p.Prime).pos depth⟩)) rfl
  have hTameExponent (x : V) : x ^ (p ^ f) ^ depth = 1 := by
    have hle : depth ≤ f * depth := by
      calc
        depth = 1 * depth := (one_mul depth).symm
        _ ≤ f * depth := Nat.mul_le_mul_right depth (Nat.succ_le_of_lt hf)
    have hdiv : Qn ∣ (p ^ f) ^ depth := by
      rw [← pow_mul]
      exact Nat.pow_dvd_pow p hle
    obtain ⟨k, hk⟩ := hdiv
    rw [hk, pow_mul, scalarFirstCoordinates_pow_prime Qn I x, one_pow]
  have hTame : c = d₁ := tamePowerCharacters_eq_of_frobenius (p ^ f) M depth
    J.toOpenSubgroup d hd a ha hTameExponent c d₁ hTamePoint
  let Q : ℕ+ := ⟨Qn, pow_pos (Fact.out : p.Prime).pos depth⟩
  obtain ⟨_, hComm, hExponent, hPowers⟩ :=
    scalarTargetReduction_properties_of_action Q I q α hαker eC
  obtain ⟨Φ, hOver, hSurj, hSec, hRed⟩ := exists_surjective_directMarkedScalarLift Qn π s hs
    κ (OpenNormalSubgroup.quotientProj_surjective J) ρ ι hι u hEquiv
      r₀ hComm hExponent hPowers H hH
      (fun x => hWild x) (fun t =>
        DFunLike.congr_fun hTame (⟨t.1, quotientProj_eq_one_iff.mp t.2⟩ : J.toSubgroup))
  have hΦ (x : G) : q (Φ x).right = κ (π x) := DFunLike.congr_fun hOver x
  refine ⟨Φ, hΦ, hSurj, hSec, ?_⟩
  intro x
  have hr := hRed (L.symm x)
  change _ = h (L (L.symm x)) at hr
  rw [L.apply_symm_apply] at hr
  exact hr

end FullTarget

end JannsenWingberg.Arithmetic
