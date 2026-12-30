/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.ModelRegularNondegenerate
public import Nyll.JannsenWingberg.Cohomology.ModelRegularGroupRing
public import Nyll.JannsenWingberg.Cohomology.ModelRegularMarkedCup
public import Nyll.GaloisCohomology.ProP.ContinuousH1CupProduct
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # A perfect form from the actual marked model regular cup -/

public section

noncomputable section

namespace JannsenWingberg.Model

open ClassFormation ClassFieldTower.Cohomology ClassFieldTower.ProP
open ClassFieldTower.ProP.FreeProPH2Cocycle
open ProCGroups.Presentations ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)

attribute [local instance] continuousH1ZModModule

local notation "π₂" => primeIdempotent (Subtype.mk 2 Nat.prime_two)

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier p))

local notation "T" => TamePresentation.Carrier p
local notation "Δ" => T ⧸ (J : Subgroup T)
local notation "π" => tameProjection p h
local notation "X" => markedPreimage π J
local notation "H" => ContinuousH1ZMod (p := p) (G := X)

local instance instMarkedRegularPerfectTopologicalGroup
    {A B : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (v : A →ₜ* B) (K : OpenNormalSubgroup B) :
    IsTopologicalGroup (markedPreimage v K) :=
  inferInstanceAs (IsTopologicalGroup (↥(markedPreimage v K : Subgroup A)))

/-- The actual cup on the marked regular slice gives a perfect alternating form
for the specified injective trace. Nondegeneracy follows from the relator's
computed regular determinant, without identifying independently chosen traces. -/
theorem exists_modelRegularCup_perfectAlternatingForm (hp : 2 < p) [Finite Δ]
    (s : Δ → T) (hs : Function.RightInverse s (quotientProj J))
    (χ : Δ →* ℤ_[p]ˣ)
    (hχσ : χ (quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1)
    (hOrder : orderOf (Units.map (PadicInt.toZModPow (p := p) 1).toMonoidHom h) = p - 1)
    (u x₀ x₁ : X) (t₀ : T) (hu : u.val = tameSection p h t₀)
    (hx₀ : x₀.val = generator p h .wildZero) (hx₁ : x₁.val = generator p h .wildOne)
    (E : H ≃ₗ[ZMod p] (ZMod p × ZMod p × (Δ → ZMod p)))
    (hEval : ∀ c, E c = (c (Additive.ofMul u), c (Additive.ofMul x₀),
      fun δ => c (Additive.ofMul (MulAut.conjNormal (tameSection p h (s δ)) x₁))))
    (tr : continuousCohomologyZModPLifted p X 2 →ₗ[ZMod p] ZMod p)
    (htr : Function.Injective tr) :
    let r (a : Δ → ZMod p) := E.symm (0, 0, a)
    ∃ b : (Δ → ZMod p) ≃ₗ[ZMod p] Module.Dual (ZMod p) (Δ → ZMod p),
      (∀ x y, b x y = tr (continuousH1CupClassLifted (r x) (r y))) ∧
      ∀ x, b x x = 0 := by
  classical
  intro r
  let : Fintype Δ := Fintype.ofFinite Δ
  let : DiscreteTopology Δ := inferInstance
  let R := ZMod p
  let V := Δ → R
  let C := ZMod.ringEquivCongr (pow_one p)
  let lift (a : V) : Δ → ZMod (p ^ 1) := fun z => C.symm (a z)
  let red (a : Δ → ZMod (p ^ 1)) : V := fun z => C (a z)
  have hRed (a : V) : red (lift a) = a := funext fun _ => C.apply_symm_apply _
  have hLift (a : Δ → ZMod (p ^ 1)) : lift (red a) = a :=
    funext fun _ => C.symm_apply_apply _
  let q := quotientProj J
  let σ := q (TamePresentation.sigma p)
  let τ := q (TamePresentation.tau p)
  let e := Nat.card (Subgroup.zpowers (profinitePower τ π₂) ⊔
    Subgroup.zpowers (profinitePower σ π₂) : Subgroup Δ)
  let Y := wildAuxiliaryRegularProfile p h (MonoidHom.id Δ) σ τ e
  let χ₀ := (Units.map (PadicInt.toZModPow (p := p) 1).toMonoidHom).comp χ
  have hTame : σ * τ * σ⁻¹ = τ ^ p := by
    change q (TamePresentation.sigma p) * q (TamePresentation.tau p) *
      (q (TamePresentation.sigma p))⁻¹ = q (TamePresentation.tau p) ^ p
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, TamePresentation.relation]
  obtain ⟨tr₀, htr₀, hCup⟩ := exists_modelRegularCupTrace_on_markedCoordinateSlice p h J hp
    s hs χ hχσ hχτ hh u x₀ x₁ t₀ hu hx₀ hx₁ E hEval
  let i : V →ₗ[R] H := E.symm.toLinearMap.comp
    ((0 : V →ₗ[R] R).prod ((0 : V →ₗ[R] R).prod (LinearMap.id : V →ₗ[R] V)))
  let cup := continuousH1CupProductLifted (p := p) (G := X)
  let b : V →ₗ[R] Module.Dual R V :=
    { toFun := fun x => tr.comp ((cup (i x)).comp i)
      map_add' := fun x y => by
        ext z
        simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply]
      map_smul' := fun t x => by
        ext z
        simp only [LinearMap.comp_apply, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have hTrace (x y : V) : tr₀ (continuousH1CupClassLifted (r x) (r y)) =
      C (modelCharacterTrace χ₀
      (fun z => lift x z * Y (lift y) z - lift y z * Y (lift x) z)) := by
    have hc := hCup (lift x) (lift y)
    change tr₀ (continuousH1CupClassLifted (r (red (lift x))) (r (red (lift y)))) = _ at hc
    rw [hRed x, hRed y] at hc
    exact hc
  have hb : Function.Injective b := by
    apply (injective_iff_map_eq_zero b).mpr
    intro x hx
    have hz : lift x = 0 := by
      apply eq_zero_of_regularTrace_pairing p hp h σ τ hTame χ hχσ hχτ hh hOrder (lift x)
      intro y
      apply C.injective
      rw [map_zero]
      have hc := hTrace x (red y)
      rw [hLift y] at hc
      rw [← hc]
      have hCupZero : continuousH1CupClassLifted (r x) (r (red y)) = 0 := by
        apply htr
        rw [map_zero]
        exact DFunLike.congr_fun hx (red y)
      rw [hCupZero, map_zero]
    calc
      x = red (lift x) := (hRed x).symm
      _ = red 0 := congrArg red hz
      _ = 0 := funext fun _ => C.map_zero
  let bEquiv := b.linearEquivOfInjective hb Subspace.dual_finrank_eq.symm
  refine ⟨bEquiv, fun _ _ => rfl, ?_⟩
  intro x
  have hZero : tr₀ (continuousH1CupClassLifted (r x) (r x)) = 0 := by
    rw [hTrace]
    have hz : (fun z => lift x z * Y (lift x) z - lift x z * Y (lift x) z) = 0 :=
      funext fun _ => sub_self _
    rw [hz, map_zero, map_zero]
  have hCupZero : continuousH1CupClassLifted (r x) (r x) = 0 :=
    htr₀ (hZero.trans tr₀.map_zero.symm)
  change tr (continuousH1CupClassLifted (r x) (r x)) = 0
  rw [hCupZero, map_zero]

end JannsenWingberg.Model


namespace JannsenWingberg

open scoped BigOperators MonoidAlgebra

/-- The original one-based ordered regular determinant trace equals its zero-based
group-ring block expression, with the supplied actual auxiliary convolution. -/
theorem orderedRegularTrace_eq_groupRing
    {R Δ : Type*} [CommRing R] [Group Δ] [Fintype Δ]
    (χ : Δ →* Rˣ) (n : ℕ) (c : R[Δ])
    (Y : (Δ → R) → Δ → R)
    (hY : ∀ (x : R[Δ]) (z : Δ), Y (fun t => x.coeff t) z =
      (x * twistedGroupAlgebraStar (1 : Δ →* Rˣ) c).coeff z)
    (A B : Fin n → R[Δ]) :
    let q := twistedGroupAlgebraStar (1 : Δ →* Rˣ) c
    let D := twistedGroupAlgebraStar χ⁻¹ q - q
    let pad (V : Fin n → R[Δ]) (j : ℕ) := if hj : j < n then V ⟨j, hj⟩ else 0
    let seq (V : Fin n → R[Δ]) (j : ℕ) : Δ → R :=
      if hj : j < n + 1 then
        Fin.cases (motive := fun _ : Fin (n + 1) => Δ → R) 0
          (fun i z => (V i).coeff z) ⟨j, hj⟩ else 0
    let det (i j : ℕ) (z : Δ) := seq A i z * seq B j z - seq B i z * seq A j z
    let C (z : Δ) :=
      if n % 2 = 0 then
        ((List.range (n / 2)).map (fun j => det (2 * j + 1) (2 * j + 2) z)).sum
      else
        seq A 1 z * Y (seq B 1) z - seq B 1 z * Y (seq A 1) z +
          ((List.range ((n - 1) / 2)).map (fun j => det (2 * j + 2) (2 * j + 3) z)).sum
    modelCharacterTrace χ C =
      (if n % 2 = 0 then 0 else
        (pad A 0 * D * twistedGroupAlgebraStar χ⁻¹ (pad B 0)).coeff 1) +
      ∑ j ∈ Finset.range (n / 2),
        (pad A (n % 2 + 2 * j) *
            twistedGroupAlgebraStar χ⁻¹ (pad B (n % 2 + 2 * j + 1)) -
          pad A (n % 2 + 2 * j + 1) *
            twistedGroupAlgebraStar χ⁻¹ (pad B (n % 2 + 2 * j))).coeff 1 := by
  classical
  intro q D pad seq det C
  have hSeq (V : Fin n → R[Δ]) (j : ℕ) :
      seq V (j + 1) = fun z => (pad V j).coeff z := by
    by_cases hj : j < n
    · have hj' : j + 1 < n + 1 := Nat.succ_lt_succ hj
      change (if h : j + 1 < n + 1 then
        Fin.cases (motive := fun _ : Fin (n + 1) => Δ → R) 0
          (fun i z => (V i).coeff z) ⟨j + 1, h⟩ else 0) = _
      rw [dite_eq_left hj']
      change (fun z => (V ⟨j, hj⟩).coeff z) = fun z => (pad V j).coeff z
      change _ = fun z => (if h : j < n then V ⟨j, h⟩ else 0).coeff z
      rw [dite_eq_left hj]
    · have hj' : ¬ j + 1 < n + 1 := by omega
      change (if h : j + 1 < n + 1 then
        Fin.cases (motive := fun _ : Fin (n + 1) => Δ → R) 0
          (fun i z => (V i).coeff z) ⟨j + 1, h⟩ else 0) = _
      rw [dite_eq_right hj']
      change (0 : Δ → R) = fun z => (if h : j < n then V ⟨j, h⟩ else 0).coeff z
      rw [dite_eq_right hj]
      rfl
  have hSum (m : ℕ) (v : ℕ → R) :
      ((List.range m).map v).sum = ∑ j ∈ Finset.range m, v j := by
    induction m with
    | zero => rfl
    | succ m ih => rw [List.sum_range_succ, Finset.sum_range_succ, ih]
  have hC : C = fun z =>
      (if n % 2 = 0 then 0 else
        (pad A 0).coeff z * (pad B 0 * q).coeff z -
          (pad B 0).coeff z * (pad A 0 * q).coeff z) +
      ∑ j ∈ Finset.range (n / 2),
        ((pad A (n % 2 + 2 * j)).coeff z * (pad B (n % 2 + 2 * j + 1)).coeff z -
          (pad B (n % 2 + 2 * j)).coeff z * (pad A (n % 2 + 2 * j + 1)).coeff z) := by
    funext z
    change (if n % 2 = 0 then
      ((List.range (n / 2)).map (fun j => det (2 * j + 1) (2 * j + 2) z)).sum
      else seq A 1 z * Y (seq B 1) z - seq B 1 z * Y (seq A 1) z +
        ((List.range ((n - 1) / 2)).map (fun j => det (2 * j + 2) (2 * j + 3) z)).sum) = _
    by_cases he : n % 2 = 0
    · rw [ite_eq_left he, ite_eq_left he, zero_add, hSum]
      apply Finset.sum_congr rfl
      intro j _
      change seq A (2 * j + 1) z * seq B ((2 * j + 1) + 1) z -
        seq B (2 * j + 1) z * seq A ((2 * j + 1) + 1) z = _
      rw [hSeq, hSeq, hSeq, hSeq, he, zero_add]
    · have hmod : n % 2 = 1 := by omega
      have hdiv : (n - 1) / 2 = n / 2 := by omega
      rw [ite_eq_right he, ite_eq_right he, hdiv, hSum]
      apply congrArg₂ (· + ·)
      · rw [hSeq A 0, hSeq B 0, hY, hY]
      · apply Finset.sum_congr rfl
        intro j _
        change seq A ((2 * j + 1) + 1) z * seq B ((2 * j + 2) + 1) z -
          seq B ((2 * j + 1) + 1) z * seq A ((2 * j + 2) + 1) z = _
        rw [hSeq, hSeq, hSeq, hSeq, hmod, Nat.add_comm 1 (2 * j)]
  rw [hC]
  exact regularBlocks_trace_eq_groupRing χ n c A B

end JannsenWingberg

namespace JannsenWingberg.FiniteExtensionModel

open ClassFormation ClassFieldTower.Cohomology ClassFieldTower.ProP
open ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)
open scoped BigOperators MonoidAlgebra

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
local notation "π₂" => primeIdempotent (Subtype.mk 2 Nat.prime_two)

/-- The full integral regular cup is perfect for the supplied coordinate
marking and faithful trace. The original odd word supplies its own unit skew
kernel, and all remaining regular coordinates occur in their original order.
No independently selected trace or regular coordinate chart is substituted. -/
theorem exists_integral_modelRegularCup_perfectAlternatingForm
    (hp : 2 < p) (hDepth : 0 < depth) [Finite Δ]
    (reps : Δ → T) (hReps : Function.RightInverse reps (quotientProj J))
    (χ : Δ →* Rˣ)
    (hχσ : (χ (quotientProj J (TamePresentation.sigma (p ^ f))) : R) =
      PadicInt.toZModPow depth (g : ℤ_[p]))
    (hχτ : χ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ t : T, PadicInt.toZModPow depth (β t : ℤ_[p]) =
      (↑((χ (quotientProj J t))⁻¹) : R))
    (u : X) (x : Fin (n + 1) → X) (t₀ : T)
    (hu : u.val = tameSection p f n depth g β a b t₀)
    (hx : ∀ i, (x i).val = generator p f n depth g β a b (.inr i))
    (E : H ≃ₗ[R] (R × R × (Fin n → Δ → R)))
    (hEval : ∀ z, E z = (z (Additive.ofMul u), z (Additive.ofMul (x 0)),
      fun i δ => z (Additive.ofMul
        (MulAut.conjNormal (tameSection p f n depth g β a b (reps δ)) (x i.succ)))))
    (tr : continuousCohomologyZModPLifted (p ^ depth) X 2 →ₗ[R] R)
    (htr : Function.Injective tr) :
    let red := ZMod.castHom (dvd_pow_self p hDepth.ne') (ZMod p)
    let η₀ := (Units.map red.toMonoidHom).comp χ⁻¹
    let σ := quotientProj J (TamePresentation.sigma (p ^ f))
    let τ := quotientProj J (TamePresentation.tau (p ^ f))
    (n % 2 ≠ 0 → Odd f ∧ η₀ τ ^ ((p - 1) / 2) = -1 ∧
      IsSquare (-(η₀ (σ * τ ^ a) : ZMod p)) ∧
      ¬ IsSquare (-(η₀ (σ * τ ^ b) : ZMod p))) →
    let r (A : Fin n → Δ → R) : H := E.symm (0, 0, A)
    ∃ B : (Fin n → Δ → R) ≃ₗ[R] Module.Dual R (Fin n → Δ → R),
      (∀ A C, B A C = tr (continuousH1CupClassLifted (p := p ^ depth) (G := X)
        (r A) (r C))) ∧ ∀ A, B A A = 0 := by
  classical
  intro red η₀ σ τ hOdd r
  let : Fintype Δ := Fintype.ofFinite Δ
  let : NeZero (p ^ depth) := ⟨pow_ne_zero depth (Fact.out : p.Prime).ne_zero⟩
  let V := Fin n → Δ → R
  let q := quotientProj J
  let s := profinitePower σ π₂
  let t := profinitePower τ π₂
  let U := t ^ (p + 1)
  let V₁ := s * t ^ a
  let W := s * t ^ b
  let Z := t ^ ((p + 1) / 2)
  let N := Nat.card (Subgroup.zpowers t ⊔ Subgroup.zpowers s : Subgroup Δ) * (p - 1)
  let j := MonoidAlgebra.of R Δ
  let P (v : Δ) := (N : R)⁻¹ • ∑ k ∈ Finset.range N,
    MonoidAlgebra.single (v ^ 2) (↑((χ v)⁻¹) : R) ^ k
  let c := j U + j V₁ * P U + (j W + j Z) * P V₁ * P U
  let ρ : Δ →* (Δ → R) ≃ₗ[R] (Δ → R) :=
    characterRightTranslationAction.comp (MonoidHom.id Δ)
  let P' (v : Δ) (A : Δ → R) :=
    weightedInertiaAverage ρ (↑((χ v)⁻¹) : R) (v ^ 2) N (N : R)⁻¹ A
  let Y (A : Δ → R) :=
    ρ U A + ρ V₁ (P' U A) + ρ W (P' V₁ (P' U A)) + ρ Z (P' V₁ (P' U A))
  have hY (A : R[Δ]) (z : Δ) :
      Y (fun δ => A.coeff δ) z =
        (A * twistedGroupAlgebraStar (1 : Δ →* Rˣ) c).coeff z :=
    (wildAuxiliary_groupRing p depth hp f β a b q χ hβ).2.2 A z
  have hTame : σ * τ * σ⁻¹ = τ ^ (p ^ f) := by
    change q (TamePresentation.sigma (p ^ f)) * q (TamePresentation.tau (p ^ f)) *
      (q (TamePresentation.sigma (p ^ f)))⁻¹ = q (TamePresentation.tau (p ^ f)) ^ (p ^ f)
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, TamePresentation.relation]
  have hRadical := eq_zero_of_integral_regularBlocks_pairing hp depth hDepth n f χ⁻¹
    σ τ a b hTame hOdd
  have suppliedTrace := exists_integral_modelRegularCupTrace_on_markedCoordinateSlice
    p f n depth hf g β a b J hp reps hReps χ hχσ hχτ hβ u x t₀ hu hx E hEval
  obtain ⟨tr₀, htr₀, hTrace⟩ := suppliedTrace
  let i : V →ₗ[R] H := E.symm.toLinearMap.comp
    ((0 : V →ₗ[R] R).prod ((0 : V →ₗ[R] R).prod (LinearMap.id : V →ₗ[R] V)))
  let cup := continuousH1CupProductLifted (p := p ^ depth) (G := X)
  let form : V →ₗ[R] Module.Dual R V :=
    { toFun := fun A => tr.comp ((cup (i A)).comp i)
      map_add' := fun A B => by
        ext C
        simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply]
      map_smul' := fun t A => by
        ext C
        simp only [LinearMap.comp_apply, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have hInj : Function.Injective form := by
    apply (injective_iff_map_eq_zero form).mpr
    intro A hA
    let lift (A : V) (k : Fin n) : R[Δ] :=
      MonoidAlgebra.coeffEquiv.symm (Finsupp.equivFunOnFinite.symm (A k))
    have hCoeff (A : V) (k : Fin n) (δ : Δ) : (lift A k).coeff δ = A k δ := rfl
    have hCupZero (B : V) :
        continuousH1CupClassLifted (p := p ^ depth) (G := X) (r A) (r B) = 0 := by
      apply htr
      rw [map_zero]
      exact DFunLike.congr_fun hA B
    have hLift : lift A = 0 := by
      apply hRadical (lift A)
      intro B
      have hOrdered := orderedRegularTrace_eq_groupRing χ n c Y hY (lift A) B
      have hActual := hTrace A (fun k δ => (B k).coeff δ)
      exact hOrdered.symm.trans (hActual.symm.trans
        ((congrArg tr₀ (hCupZero (fun k δ => (B k).coeff δ))).trans tr₀.map_zero))
    funext k δ
    change A k δ = 0
    rw [← hCoeff A k δ, hLift]
    rfl
  let basis : Module.Basis (Σ _ : Fin n, Δ) R V :=
    Pi.basis (fun _ : Fin n => Pi.basisFun R Δ)
  have hSurj : Function.Surjective form :=
    (Finite.injective_iff_surjective_of_equiv basis.toDualEquiv.toEquiv).mp hInj
  let B := LinearEquiv.ofBijective form ⟨hInj, hSurj⟩
  refine ⟨B, fun _ _ => rfl, ?_⟩
  intro A
  have hListZero (L : List ℕ) : (L.map (fun _ => (0 : R))).sum = 0 := by
    induction L with
    | nil => rfl
    | cons k L ih => rw [List.map_cons, List.sum_cons, ih, zero_add]
  have hTraceZero :
      tr₀ (continuousH1CupClassLifted (p := p ^ depth) (G := X) (r A) (r A)) = 0 := by
    have hActual := hTrace A A
    simp only [sub_self, hListZero, add_zero, ite_self] at hActual
    exact hActual.trans (modelCharacterTrace χ).map_zero
  have hCupZero : continuousH1CupClassLifted (p := p ^ depth) (G := X)
      (r A) (r A) = 0 := htr₀ (hTraceZero.trans tr₀.map_zero.symm)
  change tr (continuousH1CupClassLifted (p := p ^ depth) (G := X) (r A) (r A)) = 0
  exact (congrArg tr hCupZero).trans tr.map_zero

end JannsenWingberg.FiniteExtensionModel
