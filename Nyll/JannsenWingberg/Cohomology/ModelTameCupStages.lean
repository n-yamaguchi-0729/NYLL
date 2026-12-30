/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ProP.PresentationQuotientEquiv
public import Nyll.JannsenWingberg.Cohomology.ModelH2Bound
public import Nyll.JannsenWingberg.Cohomology.ModelTameCup
public import Nyll.JannsenWingberg.Cohomology.SplitStageDegreeRefinement

/-! # Nonzero model cup products on the actual factorial tame stages -/

public section

namespace JannsenWingberg.Model

open ClassFieldTower.Cohomology ClassFieldTower.ProP
open ProCGroups.WreathProducts TamePresentation
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_eq_one_iff)

variable (p : ℕ) [Fact p.Prime]

/-- The two scalar face characters on a factorial stage have nonzero cup. Their
evaluations identify the unramified and cyclotomic coordinates and vanish on the regular
generators. -/
theorem exists_nonzero_marked_tame_cup_on_factorial_stage (hp : 2 < p) (h : ℤ_[p]ˣ)
    {M : ℕ} (hM : 0 < M) (m : ℕ) (χ : Stage p M m →* ℤ_[p]ˣ)
    (hχσ : χ (stageProjection p M m (sigma p)) = 1)
    (hχτ : χ (stageProjection p M m (tau p)) = h) (hh : h ^ (p - 1) = 1) :
    let X := ((stageProjection p M m).comp (tameProjection p h)).toMonoidHom.ker
    ∃ a b : ContinuousH1ZMod (p := p) (G := X),
      continuousH1CupClassLifted a b ≠ 0 ∧
      (∀ u : X, u.val = tameSection p h (sigma p ^ frobeniusPeriod M m) →
        a (Additive.ofMul u) = 1 ∧ b (Additive.ofMul u) = 0) ∧
      (∀ x₀ : X, x₀.val = generator p h .wildZero →
        a (Additive.ofMul x₀) = 0 ∧ b (Additive.ofMul x₀) = 1) ∧
      ∀ (t : TamePresentation.Carrier p) (x₁ : X),
        x₁.val = tameSection p h t * generator p h .wildOne * (tameSection p h t)⁻¹ →
        a (Additive.ofMul x₁) = 0 ∧ b (Additive.ofMul x₁) = 0 := by
  have hprime : p.Prime := Fact.out
  let e := inertiaPeriod p M m
  let f := frobeniusPeriod M m
  let Δ := Stage p M m
  have he : 0 < e := inertiaPeriod_pos hprime.one_lt hM m
  have hf : 0 < f := frobeniusPeriod_pos hM m
  have hQ : 0 < p ^ 1 := pow_pos hprime.pos 1
  let : NeZero e := ⟨he.ne'⟩
  let : NeZero (f * p ^ 1) := ⟨(Nat.mul_pos hf hQ).ne'⟩
  let : Finite Δ := stage_finite hprime.one_lt hM m
  let : DiscreteTopology Δ := inferInstance
  obtain ⟨hf', h', q, κ, v, _, hproj, hds, hdt, hshift⟩ :=
    exists_stage_degree_refinement hprime.one_lt hM hQ m
  let T := Multiplicative (ZMod e) ⋊[finiteFrobeniusAction hf' h'] Multiplicative (ZMod (f * p ^ 1))
  let : TopologicalSpace T := ⊥
  let : DiscreteTopology T := ⟨rfl⟩
  let : Finite T := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : MulAction T Δ :=
    { smul := fun t z => z * κ t⁻¹
      one_smul := fun z => by
        change z * κ 1⁻¹ = z
        rw [inv_one, map_one, mul_one]
      mul_smul := fun t u z => by
        change z * κ (t * u)⁻¹ = (z * κ u⁻¹) * κ t⁻¹
        rw [mul_inv_rev, map_mul, mul_assoc] }
  have hTranslate (t : T) (z : Δ) : t⁻¹ • z = z * κ t := by
    change z * κ (t⁻¹)⁻¹ = z * κ t
    rw [inv_inv]
  let I := Multiplicative (ZMod e)
  let : Fintype I := Fintype.ofFinite I
  have hI : ¬ p ∣ Fintype.card I := by
    have hcard : Fintype.card I = e := Nat.card_eq_fintype_card.symm.trans (Nat.card_zmod e)
    rw [hcard]
    intro heDiv
    have hpow : p ∣ p ^ f := dvd_pow_self p hf.ne'
    have hsum : p ^ f = e + 1 := (Nat.sub_add_cancel (pow_pos hprime.pos f)).symm
    rw [hsum] at hpow
    exact hprime.not_dvd_one ((Nat.dvd_add_iff_right heDiv).2 hpow)
  have hκ : Function.Surjective (κ.comp q) := hproj.symm ▸ stageProjection_surjective p M m
  let d : T →* Multiplicative (ZMod (f * p ^ 1)) := SemidirectProduct.rightHom
  have hi (t : T) (z : Δ) :
      (v (t⁻¹ • z)).2 = unramifiedShift f (p ^ 1) (d t).toAdd (v z).2 := by
    rw [hTranslate]
    exact hshift t z
  have hχσ' : χ (κ (q (sigma p))) = 1 := by
    rw [show κ (q (sigma p)) = stageProjection p M m (sigma p) from
      DFunLike.congr_fun hproj (sigma p)]
    exact hχσ
  have hχτ' : χ (κ (q (tau p))) = h := by
    rw [show κ (q (tau p)) = stageProjection p M m (tau p) from
      DFunLike.congr_fun hproj (tau p)]
    exact hχτ
  let u := ZMod.ringEquivCongr (pow_one p)
  let half := u.symm ((2 : ZMod p)⁻¹)
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide)
      ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp hz))
  have hhalf : half + half = 1 := by
    apply u.injective
    rw [map_add, show u half = (2 : ZMod p)⁻¹ from u.apply_symm_apply _, map_one, ← two_mul]
    exact mul_inv_cancel₀ htwo
  let W := PermutationalWreathProduct (Heisenberg half) Δ T
  let : TopologicalSpace W := ⊥
  let : DiscreteTopology W := ⟨rfl⟩
  have hCup := exists_nonzero_marked_tame_cup_of_degree_refinement p hp h hf v hI q κ hκ hTranslate
    d hi hds hdt χ hχσ' hχτ' hh hhalf
  rw [hproj] at hCup
  exact hCup

/-- At every factorial stage carrying the specified cyclotomic character, the actual
model inverse image has a nonzero continuous cup product with mod-`p` coefficients. -/
theorem exists_nonzero_tame_cup_on_factorial_stage (hp : 2 < p) (h : ℤ_[p]ˣ)
    {M : ℕ} (hM : 0 < M) (m : ℕ) (χ : Stage p M m →* ℤ_[p]ˣ)
    (hχσ : χ (stageProjection p M m (sigma p)) = 1)
    (hχτ : χ (stageProjection p M m (tau p)) = h) (hh : h ^ (p - 1) = 1) :
    let X := ((stageProjection p M m).comp (tameProjection p h)).toMonoidHom.ker
    ∃ a b : ContinuousH1ZMod (p := p) (G := X), continuousH1CupClassLifted a b ≠ 0 := by
  obtain ⟨a, b, hCup, _, _, _⟩ :=
    exists_nonzero_marked_tame_cup_on_factorial_stage p hp h hM m χ hχσ hχτ hh
  exact ⟨a, b, hCup⟩

/-- The continuous mod-`p` degree-two cohomology of the actual model preimage of a
factorial cyclotomic stage is finite and one-dimensional. -/
theorem finite_H2_and_finrank_eq_one_on_factorial_stage (hp : 2 < p) (h : ℤ_[p]ˣ)
    {M : ℕ} (hM : 0 < M) (m : ℕ) (χ : Stage p M m →* ℤ_[p]ˣ)
    (hχσ : χ (stageProjection p M m (sigma p)) = 1)
    (hχτ : χ (stageProjection p M m (tau p)) = h) (hh : h ^ (p - 1) = 1) :
    let X := ((stageProjection p M m).comp (tameProjection p h)).toMonoidHom.ker
    Finite (continuousCohomologyZModPLifted p X 2) ∧
      Module.finrank (ZMod p) (continuousCohomologyZModPLifted p X 2) = 1 := by
  intro X
  have hprime : p.Prime := Fact.out
  let J : OpenNormalSubgroup (TamePresentation.Carrier p) :=
    ⟨⟨stageKernel p M m, stageKernel_isOpen hprime.one_lt hM m⟩, stageKernel_normal p M m⟩
  let Y := markedPreimage (tameProjection p h) J
  let : IsTopologicalGroup Y :=
    inferInstanceAs (IsTopologicalGroup ↥Y.toOpenSubgroup.toSubgroup)
  have hσ : χ (quotientProj J (sigma p)) = 1 := hχσ
  have hτ : χ (quotientProj J (tau p)) = h := hχτ
  have hY : Finite (continuousCohomologyZModPLifted p Y 2) ∧
        Module.finrank (ZMod p) (continuousCohomologyZModPLifted p Y 2) ≤ 1 :=
    finite_H2_and_finrank_le_one_on_tamePreimage p h J χ hσ hτ hh
  have hXY (x : X) : x.val ∈ Y := by
    change tameProjection p h x.val ∈ (J : Subgroup (TamePresentation.Carrier p))
    apply (quotientProj_eq_one_iff (U := J)).mp
    exact MonoidHom.mem_ker.mp x.property
  have hYX (y : Y) : y.val ∈ X := by
    apply MonoidHom.mem_ker.mpr
    change quotientProj J (tameProjection p h y.val) = 1
    exact (quotientProj_eq_one_iff (U := J)).mpr y.property
  let u : X ≃ₜ* Y :=
    { toFun := fun x => ⟨x.val, hXY x⟩
      invFun := fun y => ⟨y.val, hYX y⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      continuous_toFun := continuous_subtypeVal.subtype_mk hXY
      continuous_invFun := continuous_subtypeVal.subtype_mk hYX }
  let eH2 := continuousCohomologyZModPLiftedLinearEquiv (p := p) u 2
  let : Finite (continuousCohomologyZModPLifted p Y 2) := hY.1
  let : Finite (continuousCohomologyZModPLifted p X 2) := Finite.of_equiv _ eH2.toEquiv
  let : Module.Finite (ZMod p) (continuousCohomologyZModPLifted p X 2) := Module.Finite.of_finite
  obtain ⟨a, b, hCup⟩ := exists_nonzero_tame_cup_on_factorial_stage p hp h hM m χ hχσ hχτ hh
  have hPos : 0 < Module.finrank (ZMod p) (continuousCohomologyZModPLifted p X 2) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨continuousH1CupClassLifted a b, hCup⟩
  have hBound : Module.finrank (ZMod p) (continuousCohomologyZModPLifted p X 2) ≤ 1 :=
    eH2.finrank_eq ▸ hY.2
  exact ⟨inferInstance, Nat.le_antisymm hBound hPos⟩

end JannsenWingberg.Model


namespace JannsenWingberg.FiniteExtensionModel

open ProCGroups ProCGroups.ProC ProCGroups.WreathProducts TamePresentation
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)
open ClassFieldTower.Cohomology ClassFieldTower.ProP

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime] (f n depth : ℕ) (hf : 0 < f)
variable (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f)))

local notation "Tame" => TamePresentation.Carrier (p ^ f)
local notation "Δ" => Tame ⧸ J.toSubgroup
local notation "R" => ZMod (p ^ depth)
local notation "X" => (markedPreimage (tameProjection p f n depth g β a b hf) J :
  Subgroup (Carrier p f n depth g β a b))

/-- On the original factorial tame stage, the full model's integral scalar cup
has unit trace equal to minus the inertia period times the original Frobenius
unit. The finite degree refinement is constructed from that stage itself and
keeps its marked Frobenius, scalar wild generator, and every regular conjugate. -/
theorem exists_integral_marked_tame_cup_on_factorial_stage
    (hp : 2 < p) {M : ℕ} (hM : 0 < M) (k : ℕ)
    (hJ : J.toSubgroup = stageKernel (p ^ f) M k)
    (reps : Δ → Tame) (hReps : Function.RightInverse reps (quotientProj J))
    (χ : Δ →* Rˣ)
    (hχσ : (χ (quotientProj J (sigma (p ^ f))) : R) =
      PadicInt.toZModPow depth (g : ℤ_[p]))
    (hχτ : χ (quotientProj J (tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZModPow depth (β (tau (p ^ f) ^ j) : ℤ_[p]) =
      (↑((χ (quotientProj J (tau (p ^ f))))⁻¹) : R) ^ j) :
    ∃ (ν η : ContinuousH1ZMod (p := p ^ depth) (G := X))
      (tr : continuousCohomologyZModPLifted (p ^ depth) X 2 →ₗ[R] R),
      Function.Injective tr ∧
      tr (continuousH1CupClassLifted (p := p ^ depth) (G := X) ν η) =
        -(inertiaPeriod (p ^ f) M k : R) * PadicInt.toZModPow depth (g : ℤ_[p]) ∧
      IsUnit (tr (continuousH1CupClassLifted (p := p ^ depth) (G := X) ν η)) ∧
      (∀ u : X, u.val = tameSection p f n depth g β a b
          (sigma (p ^ f) ^ frobeniusPeriod M k) →
        ν (Additive.ofMul u) = 1 ∧ η (Additive.ofMul u) = 0) ∧
      (∀ x₀ : X, x₀.val = generator p f n depth g β a b (.inr 0) →
        ν (Additive.ofMul x₀) = 0 ∧ η (Additive.ofMul x₀) = 1) ∧
      ∀ (i : Fin n) (t : Tame) (x : X),
        x.val = tameSection p f n depth g β a b t *
          generator p f n depth g β a b (.inr i.succ) *
            (tameSection p f n depth g β a b t)⁻¹ →
        ν (Additive.ofMul x) = 0 ∧ η (Additive.ofMul x) = 0 := by
  classical
  have hprime : p.Prime := Fact.out
  have hq : 1 < p ^ f := Nat.one_lt_pow hf.ne' hprime.one_lt
  let e := inertiaPeriod (p ^ f) M k
  let m := frobeniusPeriod M k
  have he : 0 < e := inertiaPeriod_pos hq hM k
  have hm : 0 < m := frobeniusPeriod_pos hM k
  have hQ : 0 < p ^ depth := pow_pos hprime.pos depth
  let : NeZero e := ⟨he.ne'⟩
  let : NeZero (m * p ^ depth) := ⟨(Nat.mul_pos hm hQ).ne'⟩
  let : Finite (Stage (p ^ f) M k) := stage_finite hq hM k
  let : DiscreteTopology (Stage (p ^ f) M k) := inferInstance
  obtain ⟨hm', h', q, κ₀, v₀, _, hproj, hds, hdt, hshift⟩ :=
    exists_stage_degree_refinement hq hM hQ k
  let T := Multiplicative (ZMod e) ⋊[finiteFrobeniusAction hm' h']
    Multiplicative (ZMod (m * p ^ depth))
  let : TopologicalSpace T := ⊥
  let : DiscreteTopology T := ⟨rfl⟩
  let : Finite T := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let j : Δ ≃* Stage (p ^ f) M k := QuotientGroup.quotientMulEquivOfEq hJ
  let jC : Stage (p ^ f) M k →ₜ* Δ :=
    ⟨j.symm.toMonoidHom, continuous_of_discreteTopology⟩
  let κ : T →ₜ* Δ := jC.comp κ₀
  have hκ : κ.comp q = quotientProj J := by
    apply ContinuousMonoidHom.ext
    intro t
    have ht : j (quotientProj J t) = stageProjection (p ^ f) M k t :=
      QuotientGroup.quotientMulEquivOfEq_mk hJ t
    have hprojValue : κ₀ (q t) = stageProjection (p ^ f) M k t :=
      DFunLike.congr_fun hproj t
    change j.symm (κ₀ (q t)) = quotientProj J t
    rw [hprojValue, ← ht, j.symm_apply_apply]
  let act : MulAction T Δ :=
    { smul := fun t z => z * κ t⁻¹
      one_smul := fun z => by
        change z * κ (1 : T)⁻¹ = z
        rw [inv_one, map_one, mul_one]
      mul_smul := fun t u z => by
        change z * κ (t * u)⁻¹ = (z * κ u⁻¹) * κ t⁻¹
        rw [mul_inv_rev, map_mul, mul_assoc] }
  have hTranslate (t : T) (z : Δ) :
      @SMul.smul T Δ act.toSMul t⁻¹ z = z * κ t := by
    change z * κ (t⁻¹)⁻¹ = z * κ t
    rw [inv_inv]
  let I := Multiplicative (ZMod e)
  let : Fintype I := Fintype.ofFinite I
  have hCard : Fintype.card I = e :=
    Nat.card_eq_fintype_card.symm.trans (Nat.card_zmod e)
  have hI : ¬ p ∣ Fintype.card I := by
    rw [hCard]
    intro heDiv
    have hpow : p ∣ (p ^ f) ^ m :=
      (dvd_pow_self p hf.ne').trans (dvd_pow_self (p ^ f) hm.ne')
    have hsum : (p ^ f) ^ m = e + 1 :=
      (Nat.sub_add_cancel (pow_pos (pow_pos hprime.pos f) m)).symm
    rw [hsum] at hpow
    exact hprime.not_dvd_one ((Nat.dvd_add_iff_right heDiv).2 hpow)
  let v : Δ ≃ I × Fin m := j.toEquiv.trans v₀
  let d : T →* Multiplicative (ZMod (m * p ^ depth)) := SemidirectProduct.rightHom
  have hi (t : T) (z : Δ) :
      (v (@SMul.smul T Δ act.toSMul t⁻¹ z)).2 =
        unramifiedShift m (p ^ depth) (d t).toAdd (v z).2 := by
    rw [hTranslate]
    change (v₀ (j (z * κ t))).2 = _
    rw [map_mul j]
    change (v₀ (j z * j (j.symm (κ₀ t)))).2 = _
    rw [j.apply_symm_apply]
    exact hshift t (j z)
  have suppliedCup := exists_integral_marked_tame_cup_of_degree_refinement
    p f n depth hf g β a b J hp reps hReps χ hχσ hχτ hβ hm v hI q κ hκ
    hTranslate d hi hds hdt
  obtain ⟨ν, η, tr, htr, hCup, hUnit, hU, hZero, hRegular⟩ := suppliedCup
  refine ⟨ν, η, tr, htr, ?_, hUnit, hU, hZero, hRegular⟩
  simpa only [hCard] using hCup

end JannsenWingberg.FiniteExtensionModel
