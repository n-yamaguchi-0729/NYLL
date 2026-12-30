/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.ScalarTargetReduction
public import Nyll.JannsenWingberg.Arithmetic.InitialQuotients
public import Nyll.JannsenWingberg.Cohomology.ModelCharacterCoordinates
public import Nyll.JannsenWingberg.Lifting.FirstLayerDuality
public import Nyll.JannsenWingberg.Lifting.ClassTwoCoordinatePresentation
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Module.Equiv.Basic
import Nyll.ProCGroups.ProP.PowerCommutatorUniversal
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # First-layer identification of the concrete model scalar quotient -/

public section

noncomputable section

namespace JannsenWingberg.Model

open ProCGroups.ProC ClassFieldTower.ProP
open ProCGroups.ProC.OpenNormalSubgroup (quotientFinite)
open scoped IsMulCommutative

variable (p : ℕ) [Fact p.Prime]

local notation "T" => TamePresentation.Carrier p
local notation "R₁" => ZMod p

private theorem card_powerCommutatorQuotient_eq_characters
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [Finite (powerCommutatorQuotient p G)] :
    Nat.card (powerCommutatorQuotient p G) = Nat.card (G →ₜ* Multiplicative R₁) := by
  let Q := powerCommutatorQuotient p G
  let : (closedPowerCommutator p G).Normal := closedPowerCommutator_normal p G
  let : IsClosed (closedPowerCommutator p G : Set G) := isClosed_closedPowerCommutator p G
  let : IsMulCommutative Q := powerCommutatorQuotient_isMulCommutative p G
  let : DiscreteTopology Q := Finite.instDiscreteTopology
  let : Module R₁ (Additive Q) :=
    AddCommGroup.zmodModule (fun x => powerCommutatorQuotient_pow_eq_one p G x.toMul)
  let : Module.Finite R₁ (Additive Q) := Module.Finite.of_finite
  let e : (Q →ₜ* Multiplicative R₁) ≃ (Q →* Multiplicative R₁) :=
    { toFun := ContinuousMonoidHom.toMonoidHom
      invFun := fun a => ⟨a, continuous_of_discreteTopology⟩
      left_inv := fun a => ContinuousMonoidHom.toMonoidHom_injective rfl
      right_inv := fun _ => rfl }
  symm
  calc
    _ = Nat.card (Q →ₜ* Multiplicative R₁) := Nat.card_congr characterPowerCommutatorQuotientEquiv
    _ = Nat.card (Q →* Multiplicative R₁) := Nat.card_congr e
    _ = Nat.card (Additive Q →+ R₁) := Nat.card_congr MonoidHom.toAdditiveLeft
    _ = Nat.card (Module.Dual R₁ (Additive Q)) :=
      Nat.card_congr (AddMonoidHom.toZModLinearMapEquiv p).toEquiv
    _ = Nat.card (Additive Q) := by
      rw [Module.natCard_eq_pow_finrank (K := R₁), Subspace.dual_finrank_eq,
        ← Module.natCard_eq_pow_finrank (K := R₁) (V := Additive Q)]
    _ = Nat.card Q := Nat.card_congr Additive.toMul

private theorem scalarFirstCoordinates_pow (p : ℕ) (Δ : Type*)
    (x : ScalarFirstCoordinates p Δ) : x ^ p = 1 := by
  apply Prod.ext
  · exact congrArg Multiplicative.ofAdd (ZModModule.char_nsmul_eq_zero (n := p) x.1.toAdd)
  · apply Multiplicative.toAdd.injective
    apply Prod.ext
    · exact ZModModule.char_nsmul_eq_zero (n := p) x.2.toAdd.1
    · funext i
      exact ZModModule.char_nsmul_eq_zero (n := p) (x.2.toAdd.2 i)

/-- For a compatible open normal tame level the mod-`p` reduction of the concrete
scalar target identifies the actual first model layer, by the exact character count. -/
theorem exists_scalarTargetFirstLayerEquiv (hp : 2 < p) (h : ℤ_[p]ˣ)
    (J : OpenNormalSubgroup T) (χ : T ⧸ J.toSubgroup →* ℤ_[p]ˣ)
    (hχσ : χ (OpenNormalSubgroup.quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (OpenNormalSubgroup.quotientProj J (TamePresentation.tau p)) = h)
    (hh : h ^ (p - 1) = 1)
    {S : Type*} [Group S]
    (q : S →* T ⧸ J.toSubgroup) (β : (T ⧸ J.toSubgroup) →* (ZMod (p ^ 2))ˣ)
    (eC : Multiplicative (ZMod (p ^ 2)) ≃* q.ker)
    [TopologicalSpace (ScalarRegularTarget p q β)] [DiscreteTopology (ScalarRegularTarget p q β)]
    (Φ : Carrier p h →ₜ* ScalarRegularTarget p q β) (hΦ : Function.Surjective Φ)
    (hMark : ∀ x, scalarRegularTargetProjection p q β (Φ x) =
      OpenNormalSubgroup.quotientProj J (tameProjection p h x)) :
    let X := (markedPreimage (tameProjection p h) J).toSubgroup
    letI : (closedPowerCommutator p X).Normal := closedPowerCommutator_normal p X
    ∃ A : powerCommutatorQuotient p X ≃* ScalarFirstCoordinates p (T ⧸ J.toSubgroup),
      ∀ x : X, A (powerCommutatorQuotientMk p X x) = scalarTargetReduction p q β eC
        ⟨Φ x.val, (hMark x.val).trans
          (OpenNormalSubgroup.quotientProj_eq_one_iff.mpr x.property)⟩ := by
  intro X
  let : (closedPowerCommutator p X).Normal := closedPowerCommutator_normal p X
  let Δ := T ⧸ J.toSubgroup
  let : Finite Δ := quotientFinite J
  let W := (scalarRegularTargetProjection p q β).ker
  let φ : X →ₜ* W :=
    ⟨(Φ.toMonoidHom.comp X.subtype).codRestrict W
      (fun x => (hMark x.val).trans (OpenNormalSubgroup.quotientProj_eq_one_iff.mpr x.property)),
        (Φ.continuous_toFun.comp continuous_subtypeVal).subtype_mk _⟩
  have hφ : Function.Surjective φ := by
    intro w
    obtain ⟨x, hx⟩ := hΦ w.val
    have hxJ : x ∈ X := by
      change tameProjection p h x ∈ J.toSubgroup
      apply OpenNormalSubgroup.quotientProj_eq_one_iff.mp
      exact (hMark x).symm.trans ((congrArg
        (scalarRegularTargetProjection p q β) hx).trans w.property)
    exact ⟨⟨x, hxJ⟩, Subtype.ext hx⟩
  let Y := ScalarFirstCoordinates p Δ
  let r : W →ₜ* Y := ⟨scalarTargetReduction p q β eC, continuous_of_discreteTopology⟩
  have hred : Function.Surjective r := (scalarTargetReduction_properties p q β eC).1
  let f := r.comp φ
  let A := powerCommutatorQuotientLift f (scalarFirstCoordinates_pow p Δ)
  have hA : Function.Surjective A := by
    intro y
    obtain ⟨x, hx⟩ := hred.comp hφ y
    exact ⟨powerCommutatorQuotientMk p X x, hx⟩
  have hCardX : Nat.card (X →ₜ* Multiplicative R₁) = p ^ (Nat.card Δ + 2) :=
    card_openTamePreimage_characters p hp h J χ hχσ hχτ hh
  let : CompactSpace X :=
    isCompact_iff_compactSpace.mp
      (markedPreimage (tameProjection p h) J).toOpenSubgroup.isClosed.isCompact
  let : Finite (X →ₜ* Multiplicative R₁) := Nat.finite_of_card_ne_zero (by
    rw [hCardX]
    exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  let : Finite (ContinuousH1ZMod (p := p) (G := X)) :=
    Finite.of_equiv _ (h1CharacterEquiv (G := X) (p := p)).symm
  let : Finite (powerCommutatorQuotient p X) :=
    powerCommutatorQuotient_finite_of_finite_continuousH1 p X
  have hCardY : Nat.card Y = p ^ (Nat.card Δ + 2) := by
    change Nat.card (R₁ × (R₁ × (Δ → R₁))) = p ^ (Nat.card Δ + 2)
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_zmod, pow_add, pow_two]
    ac_rfl
  have hCard : Nat.card (powerCommutatorQuotient p X) = Nat.card Y :=
    (card_powerCommutatorQuotient_eq_characters p).trans (hCardX.trans hCardY.symm)
  have hBij := (Nat.bijective_iff_surjective_and_card A).mpr ⟨hA, hCard⟩
  exact ⟨MulEquiv.ofBijective A.toMonoidHom hBij, fun _ => rfl⟩

end JannsenWingberg.Model


namespace JannsenWingberg.FiniteExtensionModel

open ProCGroups ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)
open ClassFieldTower.ProP

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime] (f n depth : ℕ) (hf : 0 < f)
variable (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f)))

local notation "T" => TamePresentation.Carrier (p ^ f)
local notation "Δ" => T ⧸ J.toSubgroup
local notation "R" => ZMod (p ^ depth)
local notation "π" => tameProjection p f n depth g β a b hf
local notation "X" => (markedPreimage (tameProjection p f n depth g β a b hf) J :
  Subgroup (Carrier p f n depth g β a b))
local notation "H" => ContinuousH1ZMod (p := p ^ depth) (G := X)

/-- The actual integral character coordinates of the full model construct its
marked first quotient. The returned character equivalence is the one used to
dualize the map, whose kernel is exactly the closed power-commutator subgroup;
the original Frobenius and every regular wild conjugate give the stated basis.
The same character pullback equivalence is retained with its evaluation formula. -/
theorem exists_integralFirstLayerPresentation
    (hp : 2 < p) {M : ℕ} (hM : 0 < M) (k : ℕ)
    (hJ : J.toSubgroup = TamePresentation.stageKernel (p ^ f) M k)
    (reps : Δ → T) (hReps : Function.RightInverse reps (quotientProj J))
    (χ : Δ →* Rˣ)
    (hχσ : (χ (quotientProj J (TamePresentation.sigma (p ^ f))) : R) =
      PadicInt.toZModPow depth (g : ℤ_[p]))
    (hχτ : χ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZModPow depth
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) : R) ^ j)
    {d : ℕ} (κ : Fin d ≃ Option (Option (Fin n × Δ))) :
    ∃ (u : X) (x : Fin (n + 1) → X)
      (E : H ≃ₗ[R] (R × R × (Fin n → Δ → R)))
      (r : X →ₜ* Multiplicative (Fin d → R)),
      u.val = tameSection p f n depth g β a b
        (TamePresentation.sigma (p ^ f) ^ TamePresentation.frobeniusPeriod M k) ∧
      (∀ i, (x i).val = generator p f n depth g β a b (.inr i)) ∧
      (∀ c : H, E c = (c (Additive.ofMul u), c (Additive.ofMul (x 0)),
        fun i δ => c (Additive.ofMul
          (MulAut.conjNormal (tameSection p f n depth g β a b (reps δ)) (x i.succ))))) ∧
      Function.Surjective r ∧ r.toMonoidHom.ker = closedPowerCommutator (p ^ depth) X ∧
      r u = finiteClassTwoBasis (κ.symm none) ∧
      r (x 0) = finiteClassTwoBasis (κ.symm (some none)) ∧
      (∀ (i : Fin n) (δ : Δ),
        r (MulAut.conjNormal (tameSection p f n depth g β a b (reps δ)) (x i.succ)) =
          finiteClassTwoBasis (κ.symm (some (some (i, δ))))) ∧
      ∃ C : Module.Dual R (Fin d → R) ≃ₗ[R] H,
        ∀ (l : Module.Dual R (Fin d → R)) (z : X),
          C l (Additive.ofMul z) = l (r z).toAdd := by
  classical
  let Q : ℕ+ := ⟨p ^ depth, pow_pos (Fact.out : p.Prime).pos depth⟩
  let : CompactSpace X :=
    isCompact_iff_compactSpace.mp (markedPreimage π J).toOpenSubgroup.isClosed.isCompact
  obtain ⟨u, x, _, eH, hu, hx, _, _, hEval, _⟩ :=
    exists_factorial_integral_characterCoordinates p f n depth hf g β a b J
      hp hM k hJ reps hReps χ hχσ hχτ hβ
  let reg : (Fin n × Δ → R) ≃ₗ[R] (Fin n → Δ → R) :=
    LinearEquiv.curry R R (Fin n) Δ
  let inside : (Option (Fin n × Δ) → R) ≃ₗ[R] (R × (Fin n → Δ → R)) :=
    (LinearEquiv.piOptionEquivProd R).trans ((LinearEquiv.refl R R).prodCongr reg)
  let outside : (Option (Option (Fin n × Δ)) → R) ≃ₗ[R]
      (R × R × (Fin n → Δ → R)) :=
    (LinearEquiv.piOptionEquivProd R).trans ((LinearEquiv.refl R R).prodCongr inside)
  let indexed := LinearEquiv.piCongrLeft R (fun _ : Option (Option (Fin n × Δ)) => R) κ
  let ePi : H ≃ₗ[R] (Fin d → R) := eH.trans (outside.symm.trans indexed.symm)
  have hIndexed (c : H) (i : Fin d) : ePi c i =
      (κ i).elim (eH c).1 (fun o => o.elim (eH c).2.1 (fun v => (eH c).2.2 v.1 v.2)) := by
    change (Equiv.piCongrLeft (fun _ : Option (Option (Fin n × Δ)) => R) κ).symm
      (outside.symm (eH c)) i = _
    rw [Equiv.piCongrLeft_symm_apply]
    cases κ i with
    | none => rfl
    | some o => cases o <;> rfl
  let ePiQ : ContinuousH1ZMod (p := (Q : ℕ)) (G := X) ≃ₗ[ZMod (Q : ℕ)]
      (Fin d → ZMod (Q : ℕ)) := ePi
  have suppliedFirst := exists_integralFirstLayer_dualMap Q (ι := Fin d) (G := X) ePiQ
  obtain ⟨r, hr, hValues, dual, hDual⟩ := suppliedFirst
  have hKer : r.toMonoidHom.ker = closedPowerCommutator (p ^ depth) X :=
    integralFirstLayer_ker_eq_closedPowerCommutator Q r dual hDual
  have hMarked (z : X) (j : Fin d)
      (hz : ∀ c : H, c (Additive.ofMul z) = ePi c j) : r z = finiteClassTwoBasis j := by
    apply Multiplicative.toAdd.injective
    funext i
    have hzQ (c : ContinuousH1ZMod (p := (Q : ℕ)) (G := X)) :
        c (Additive.ofMul z) = ePiQ c j := hz c
    change (r z).toAdd i = Pi.single (M := fun _ : Fin d => ZMod (Q : ℕ)) j 1 i
    rw [hValues, hzQ, ePiQ.apply_symm_apply, Pi.basisFun_apply]
    simp only [Pi.single_apply, eq_comm]
  have hU : r u = finiteClassTwoBasis (κ.symm none) := by
    apply hMarked
    intro c
    rw [hIndexed, κ.apply_symm_apply]
    exact (congrArg Prod.fst (hEval c)).symm
  have hX₀ : r (x 0) = finiteClassTwoBasis (κ.symm (some none)) := by
    apply hMarked
    intro c
    rw [hIndexed, κ.apply_symm_apply]
    exact (congrArg (fun z : R × R × (Fin n → Δ → R) => z.2.1) (hEval c)).symm
  have hXi (i : Fin n) (δ : Δ) :
      r (MulAut.conjNormal (tameSection p f n depth g β a b (reps δ)) (x i.succ)) =
        finiteClassTwoBasis (κ.symm (some (some (i, δ)))) := by
    apply hMarked
    intro c
    rw [hIndexed, κ.apply_symm_apply]
    exact (congrArg (fun z : R × R × (Fin n → Δ → R) => z.2.2 i δ) (hEval c)).symm
  exact ⟨u, x, eH, r, hu, hx, hEval, hr, hKer, hU, hX₀, hXi, dual, hDual⟩

/-- The supplied full scalar quotient identifies the actual first model
layer at the original coefficient. Its kernel and map come from the original
model quotient; the already constructed integral first presentation supplies
finiteness and the exact cardinality, without a field assumption. -/
theorem exists_integralScalarTargetFirstLayerEquiv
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
    ∀ (Φ : Carrier p f n depth g β a b →ₜ* E) (_ : Function.Surjective Φ)
      (hMark : ∀ z, ρ (Φ z) = quotientProj J (π z)),
      let : (closedPowerCommutator (p ^ depth) X).Normal :=
        closedPowerCommutator_normal (p ^ depth) X
      ∃ B : powerCommutatorQuotient (p ^ depth) X ≃*
          Model.ScalarFirstCoordinates (p ^ depth) (Fin n × Δ),
        ∀ x : X, B (powerCommutatorQuotientMk (p ^ depth) X x) =
          red ⟨Φ x.val, (hMark x.val).trans
            (ProCGroups.ProC.OpenNormalSubgroup.quotientProj_eq_one_iff.mpr x.property)⟩ := by
  classical
  intro E instTopology ρ A red Φ hΦ hMark instNormal
  let : DiscreteTopology E := ⟨rfl⟩
  let Q : ℕ+ := ⟨p ^ depth, pow_pos (Fact.out : p.Prime).pos depth⟩
  let : NeZero (p ^ depth) := ⟨pow_ne_zero depth (Fact.out : p.Prime).ne_zero⟩
  let : Finite Δ := ProCGroups.ProC.OpenNormalSubgroup.quotientFinite J
  let : Fintype Δ := Fintype.ofFinite Δ
  let I := Fin n × Δ
  let O := Option (Option I)
  let d := Fintype.card O
  let κ : Fin d ≃ O := (Fintype.equivFin O).symm
  obtain ⟨reps, hReps⟩ :=
    (ProCGroups.ProC.OpenNormalSubgroup.quotientProj_surjective J).hasRightInverse
  obtain ⟨_, _, _, r, _, _, _, hr, hKer, _, _, _⟩ :=
    exists_integralFirstLayerPresentation p f n depth hf g β a b J
      hp hM k hJ reps hReps χ hχσ hχτ hβ κ
  let eFirst : powerCommutatorQuotient (p ^ depth) X ≃* Multiplicative (Fin d → R) :=
    (QuotientGroup.quotientMulEquivOfEq hKer.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective r.toMonoidHom hr)
  let : Finite (powerCommutatorQuotient (p ^ depth) X) :=
    Finite.of_equiv (Multiplicative (Fin d → R)) eFirst.symm.toEquiv
  let indexed : (Fin d → R) ≃ₗ[R] (O → R) :=
    LinearEquiv.piCongrLeft R (fun _ : O => R) κ
  let coordinates : (Fin d → R) ≃ₗ[R] (R × R × (I → R)) :=
    indexed.trans ((LinearEquiv.piOptionEquivProd R).trans
      ((LinearEquiv.refl R R).prodCongr (LinearEquiv.piOptionEquivProd R)))
  let Y := Model.ScalarFirstCoordinates (p ^ depth) I
  let N := ρ.ker
  let φ : X →ₜ* N :=
    ⟨(Φ.toMonoidHom.comp (Subgroup.subtype X)).codRestrict N (fun x =>
      (hMark x.val).trans
        (ProCGroups.ProC.OpenNormalSubgroup.quotientProj_eq_one_iff.mpr x.property)),
      (Φ.continuous_toFun.comp continuous_subtypeVal).subtype_mk _⟩
  have hφ : Function.Surjective φ := by
    intro z
    obtain ⟨x, hx⟩ := hΦ z.val
    have hxJ : x ∈ X := by
      change π x ∈ J.toSubgroup
      exact (ProCGroups.ProC.OpenNormalSubgroup.quotientProj_eq_one_iff (U := J)).mp
        ((hMark x).symm.trans ((congrArg ρ hx).trans z.property))
    exact ⟨⟨x, hxJ⟩, Subtype.ext hx⟩
  let redₜ : N →ₜ* Y := ⟨red, continuous_of_discreteTopology⟩
  have hred : Function.Surjective redₜ :=
    (Model.scalarCoordinateReduction_surjective_of_pos Q I).comp A.surjective
  let mapFirst := redₜ.comp φ
  have hPow (y : Y) : y ^ (p ^ depth) = 1 :=
    Model.scalarFirstCoordinates_pow (p ^ depth) I y
  let B := powerCommutatorQuotientLift mapFirst hPow
  have hB : Function.Surjective B := by
    intro y
    obtain ⟨x, hx⟩ := hred.comp hφ y
    exact ⟨powerCommutatorQuotientMk (p ^ depth) X x, hx⟩
  have hCard : Nat.card (powerCommutatorQuotient (p ^ depth) X) = Nat.card Y :=
    (Nat.card_congr eFirst.toEquiv).trans (Nat.card_congr coordinates.toEquiv)
  exact ⟨MulEquiv.ofBijective B.toMonoidHom
    ((Nat.bijective_iff_surjective_and_card B).mpr ⟨hB, hCard⟩), fun _ => rfl⟩

end JannsenWingberg.FiniteExtensionModel
