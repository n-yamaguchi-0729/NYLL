/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.ModelRegularHyperbolic
public import Nyll.JannsenWingberg.Cohomology.ModelRegularMarkedCup
public import Nyll.JannsenWingberg.Cohomology.ModelRegularPerfectCup
public import Nyll.JannsenWingberg.Cohomology.ModelMarkedScalarCup
public import Nyll.JannsenWingberg.Cohomology.ModelMarkedTraceNormalization

/-! # The hyperbolic projection for the actual marked regular H¹ cup -/

public section

namespace JannsenWingberg.Model

open ClassFormation ClassFieldTower.Cohomology ClassFieldTower.ProP
open ClassFieldTower.ProP.FreeProPH2Cocycle
open ProCGroups.Presentations ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier p))

local notation "T" => TamePresentation.Carrier p
local notation "Δ" => T ⧸ (J : Subgroup T)
local notation "π" => tameProjection p h
local notation "X" => markedPreimage π J
local notation "H" => ContinuousH1ZMod (p := p) (G := X)

local instance instMarkedHyperbolicTopologicalGroup
    {A B : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (v : A →ₜ* B) (K : OpenNormalSubgroup B) :
    IsTopologicalGroup (markedPreimage v K) :=
  inferInstanceAs (IsTopologicalGroup (↥(markedPreimage v K : Subgroup A)))

/-- The equivariant projection on the regular profiles gives complementary
isotropic summands for the actual cup on the marked model regular slice. -/
theorem exists_modelRegularCup_hyperbolicProjector (hp : 2 < p) [Finite Δ]
    (s : Δ → T) (hs : Function.RightInverse s (quotientProj J))
    (χ : Δ →* ℤ_[p]ˣ)
    (hχσ : χ (quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1)
    (hOrder : orderOf (Units.map (PadicInt.toZModPow (p := p) 1).toMonoidHom h) = p - 1)
    (u x₀ x₁ : X) (t₀ : T) (hu : u.val = tameSection p h t₀)
    (hx₀ : x₀.val = generator p h .wildZero) (hx₁ : x₁.val = generator p h .wildOne)
    (E : H ≃ₗ[ZMod p] (ZMod p × ZMod p × (Δ → ZMod p)))
    (hEval : ∀ c, E c = (c (Additive.ofMul u), c (Additive.ofMul x₀),
      fun δ => c (Additive.ofMul (MulAut.conjNormal (tameSection p h (s δ)) x₁)))) :
    let r (a : Δ → ZMod p) := E.symm (0, 0, a)
    ∃ P : (Δ → ZMod p) →ₗ[ZMod p] (Δ → ZMod p), P.comp P = P ∧
      (∀ (g : Δ) (x : Δ → ZMod p), P (fun z => x (g * z)) = fun z => P x (g * z)) ∧
      (∀ x y, continuousH1CupClassLifted (r (P x)) (r (P y)) = 0) ∧
      ∀ x y, continuousH1CupClassLifted (r (x - P x)) (r (y - P y)) = 0 := by
  classical
  intro r
  let R := ZMod (p ^ 1)
  let C := ZMod.ringEquivCongr (pow_one p)
  let lift (a : Δ → ZMod p) : Δ → R := fun z => C.symm (a z)
  let red (a : Δ → R) : Δ → ZMod p := fun z => C (a z)
  let : Fintype Δ := Fintype.ofFinite Δ
  let : DiscreteTopology Δ := inferInstance
  let κ := quotientProj J
  have hTame : κ (TamePresentation.sigma p) * κ (TamePresentation.tau p) *
      (κ (TamePresentation.sigma p))⁻¹ = κ (TamePresentation.tau p) ^ p := by
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, TamePresentation.relation]
  obtain ⟨P₀, hP₀, hEquiv, hIso, hIso'⟩ := exists_regularTrace_hyperbolicProjector p hp h
    (κ (TamePresentation.sigma p)) (κ (TamePresentation.tau p)) hTame χ hχσ hχτ hh hOrder
  obtain ⟨tr, htr, hCup⟩ := exists_modelRegularCupTrace_on_markedCoordinateSlice p h J hp
    s hs χ hχσ hχτ hh u x₀ x₁ t₀ hu hx₀ hx₁ E hEval
  let P : (Δ → ZMod p) →ₗ[ZMod p] (Δ → ZMod p) := AddMonoidHom.toZModLinearMap p
    { toFun := fun x => red (P₀ (lift x))
      map_zero' := by
        have h : lift 0 = 0 := funext fun _ => C.symm.map_zero
        rw [h, P₀.map_zero]
        exact funext fun _ => C.map_zero
      map_add' := fun x y => by
        have h : lift (x + y) = lift x + lift y :=
          funext fun z => C.symm.map_add (x z) (y z)
        rw [h, P₀.map_add]
        exact funext fun z => C.map_add (P₀ (lift x) z) (P₀ (lift y) z) }
  have hLift (x : Δ → ZMod p) : lift (P x) = P₀ (lift x) :=
    funext fun _ => C.symm_apply_apply _
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    funext z
    change C (P₀ (lift (P x)) z) = C (P₀ (lift x) z)
    rw [hLift]
    exact congrArg (fun u : Δ → R => C (u z)) (LinearMap.congr_fun hP₀ (lift x))
  · intro g x
    funext z
    change C (P₀ (fun a => lift x (g * a)) z) = C (P₀ (lift x) (g * z))
    rw [hEquiv]
  · intro x y
    apply htr
    change tr (continuousH1CupClassLifted
      (r (red (P₀ (lift x)))) (r (red (P₀ (lift y))))) = tr 0
    exact (hCup _ _).trans
      ((congrArg C (hIso (lift x) (lift y))).trans (C.map_zero.trans tr.map_zero.symm))
  · intro x y
    have hSub (z : Δ → ZMod p) : z - P z = red (lift z - P₀ (lift z)) := by
      funext a
      change z a - C (P₀ (lift z) a) = C (C.symm (z a) - P₀ (lift z) a)
      rw [map_sub, C.apply_symm_apply]
    rw [hSub x, hSub y]
    apply htr
    change tr (continuousH1CupClassLifted
      (r (red (lift x - P₀ (lift x)))) (r (red (lift y - P₀ (lift y))))) = tr 0
    exact (hCup _ _).trans
      ((congrArg C (hIso' (lift x) (lift y))).trans (C.map_zero.trans tr.map_zero.symm))

end JannsenWingberg.Model


namespace JannsenWingberg

open scoped BigOperators MonoidAlgebra

private theorem regularBlocks_primePowerReduction
    {p depth : ℕ} (hDepth : 0 < depth) {G : Type*} [Group G]
    (η : G →* (ZMod (p ^ depth))ˣ) (n : ℕ) (D : (ZMod (p ^ depth))[G])
    (A B : Fin n → (ZMod (p ^ depth))[G]) :
    let red := ZMod.castHom (dvd_pow_self p hDepth.ne') (ZMod p)
    let η₀ := (Units.map red.toMonoidHom).comp η
    let F := MonoidAlgebra.primePowerReduction hDepth G
    let pad (V : Fin n → (ZMod (p ^ depth))[G]) (j : ℕ) :=
      if hj : j < n then V ⟨j, hj⟩ else 0
    let pad₀ (V : Fin n → (ZMod p)[G]) (j : ℕ) :=
      if hj : j < n then V ⟨j, hj⟩ else 0
    red ((if n % 2 = 0 then 0 else
      (pad A 0 * D * twistedGroupAlgebraStar η (pad B 0)).coeff 1) +
      ∑ j ∈ Finset.range (n / 2),
        (pad A (n % 2 + 2 * j) *
            twistedGroupAlgebraStar η (pad B (n % 2 + 2 * j + 1)) -
          pad A (n % 2 + 2 * j + 1) *
            twistedGroupAlgebraStar η (pad B (n % 2 + 2 * j))).coeff 1) =
      (if n % 2 = 0 then 0 else
        (pad₀ (fun k => F (A k)) 0 * F D *
          twistedGroupAlgebraStar η₀ (pad₀ (fun k => F (B k)) 0)).coeff 1) +
      ∑ j ∈ Finset.range (n / 2),
        (pad₀ (fun k => F (A k)) (n % 2 + 2 * j) *
            twistedGroupAlgebraStar η₀ (pad₀ (fun k => F (B k)) (n % 2 + 2 * j + 1)) -
          pad₀ (fun k => F (A k)) (n % 2 + 2 * j + 1) *
            twistedGroupAlgebraStar η₀ (pad₀ (fun k => F (B k)) (n % 2 + 2 * j))).coeff 1 := by
  intro red η₀ F pad pad₀
  have hSingle (g : G) (v : ZMod (p ^ depth)) : F (MonoidAlgebra.single g v) =
      MonoidAlgebra.single g (red v) := MonoidAlgebra.mapRingHom_single red g v
  have hStar (x : (ZMod (p ^ depth))[G]) :
      F (twistedGroupAlgebraStar η x) = twistedGroupAlgebraStar η₀ (F x) := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | single g v =>
      rw [twistedGroupAlgebraStar_single, hSingle, hSingle,
        twistedGroupAlgebraStar_single, map_mul]
      rfl
  have hPad (V : Fin n → (ZMod (p ^ depth))[G]) (j : ℕ) :
      F (pad V j) = pad₀ (fun k => F (V k)) j := by
    by_cases hj : j < n
    · simp only [pad, pad₀, dite_eq_left hj]
    · simp only [pad, pad₀, dite_eq_right hj, map_zero]
  have hCoeff (x : (ZMod (p ^ depth))[G]) : red (x.coeff 1) = (F x).coeff 1 :=
    (MonoidAlgebra.primePowerReduction_apply hDepth G x 1).symm
  rw [map_add, map_sum]
  apply congrArg₂ (· + ·)
  · by_cases hEven : n % 2 = 0
    · rw [ite_eq_left hEven, ite_eq_left hEven, map_zero]
    · rw [ite_eq_right hEven, ite_eq_right hEven, hCoeff,
        map_mul, map_mul, hStar, hPad, hPad]
  · apply Finset.sum_congr rfl
    intro j _
    rw [hCoeff, map_sub, map_mul, map_mul, hStar, hStar, hPad, hPad, hPad, hPad]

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
local notation "X" => (markedPreimage (tameProjection p f n depth g β a b hf) J :
  Subgroup (Carrier p f n depth g β a b))
local notation "H" => ContinuousH1ZMod (p := p ^ depth) (G := X)
local notation "π₂" => primeIdempotent (Subtype.mk 2 Nat.prime_two)

/-- The actual regular cup under the supplied integral trace is a unit multiple
of its original ordered group-ring block expression. The unit is obtained by
comparing the two faithful traces on the same actual marked scalar cup, so no
independent coordinate equivalence or normalization is substituted. -/
theorem exists_integral_modelRegularCup_groupRingFormula
    (hp : 2 < p) {M : ℕ} (hM : 0 < M) (k : ℕ)
    (hJ : J.toSubgroup = TamePresentation.stageKernel (p ^ f) M k)
    (reps : Δ → T) (hReps : Function.RightInverse reps (quotientProj J))
    (χ : Δ →* Rˣ)
    (hχσ : (χ (quotientProj J (TamePresentation.sigma (p ^ f))) : R) =
      PadicInt.toZModPow depth (g : ℤ_[p]))
    (hχτ : χ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ t : T, PadicInt.toZModPow depth (β t : ℤ_[p]) =
      (↑((χ (quotientProj J t))⁻¹) : R))
    (u : X) (x : Fin (n + 1) → X)
    (hu : u.val = tameSection p f n depth g β a b
      (TamePresentation.sigma (p ^ f) ^ TamePresentation.frobeniusPeriod M k))
    (hx : ∀ i, (x i).val = generator p f n depth g β a b (.inr i))
    (E : H ≃ₗ[R] (R × R × (Fin n → Δ → R)))
    (hEval : ∀ z, E z = (z (Additive.ofMul u), z (Additive.ofMul (x 0)),
      fun i δ => z (Additive.ofMul
        (MulAut.conjNormal (tameSection p f n depth g β a b (reps δ)) (x i.succ)))))
    (tr : continuousCohomologyZModPLifted (p ^ depth) X 2 →ₗ[R] R)
    (htr : Function.Injective tr) :
    let σ := quotientProj J (TamePresentation.sigma (p ^ f))
    let τ := quotientProj J (TamePresentation.tau (p ^ f))
    let s := profinitePower σ π₂
    let t := profinitePower τ π₂
    let U := t ^ (p + 1)
    let V := s * t ^ a
    let W := s * t ^ b
    let Z := t ^ ((p + 1) / 2)
    let N := Nat.card (Subgroup.zpowers t ⊔ Subgroup.zpowers s : Subgroup Δ) * (p - 1)
    let i := MonoidAlgebra.of R Δ
    let P (v : Δ) := (N : R)⁻¹ • ∑ j ∈ Finset.range N,
      MonoidAlgebra.single (v ^ 2) (↑((χ v)⁻¹) : R) ^ j
    let c₀ := i U + i V * P U + (i W + i Z) * P V * P U
    let q₀ := twistedGroupAlgebraStar (1 : Δ →* Rˣ) c₀
    let D := twistedGroupAlgebraStar χ⁻¹ q₀ - q₀
    let pad (A : Fin n → R[Δ]) (j : ℕ) := if hj : j < n then A ⟨j, hj⟩ else 0
    let r (A : Fin n → R[Δ]) : H := E.symm (0, 0, fun k δ => (A k).coeff δ)
    ∃ c : Rˣ, ∀ A B : Fin n → R[Δ],
      tr (continuousH1CupClassLifted (p := p ^ depth) (G := X) (r A) (r B)) =
        (c : R) * ((if n % 2 = 0 then 0 else
          (pad A 0 * D * twistedGroupAlgebraStar χ⁻¹ (pad B 0)).coeff 1) +
        ∑ j ∈ Finset.range (n / 2),
          (pad A (n % 2 + 2 * j) *
              twistedGroupAlgebraStar χ⁻¹ (pad B (n % 2 + 2 * j + 1)) -
            pad A (n % 2 + 2 * j + 1) *
              twistedGroupAlgebraStar χ⁻¹ (pad B (n % 2 + 2 * j))).coeff 1) := by
  classical
  intro σ τ s t U V W Z N i P c₀ q₀ D pad r
  let : NeZero (p ^ depth) := ⟨pow_ne_zero depth (Fact.out : p.Prime).ne_zero⟩
  let : Finite Δ := OpenNormalSubgroup.quotientFinite J
  let : Fintype Δ := Fintype.ofFinite Δ
  let q := quotientProj J
  let ρ : Δ →* (Δ → R) ≃ₗ[R] (Δ → R) :=
    characterRightTranslationAction.comp (MonoidHom.id Δ)
  let P' (v : Δ) (A : Δ → R) :=
    weightedInertiaAverage ρ (↑((χ v)⁻¹) : R) (v ^ 2) N (N : R)⁻¹ A
  let Y (A : Δ → R) :=
    ρ U A + ρ V (P' U A) + ρ W (P' V (P' U A)) + ρ Z (P' V (P' U A))
  have hY (A : R[Δ]) (δ : Δ) : Y (fun z => A.coeff z) δ =
      (A * twistedGroupAlgebraStar (1 : Δ →* Rˣ) c₀).coeff δ :=
    (wildAuxiliary_groupRing p depth hp f β a b q χ hβ).2.2 A δ
  have hβSeq : ∀ j : ℕ, PadicInt.toZModPow depth
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑(χ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹ : R) ^ j := by
    intro j
    rw [hβ, map_pow, map_pow, ← inv_pow, Units.val_pow_eq_pow_val]
  obtain ⟨tr₀, htr₀, hTrace⟩ := exists_integral_modelRegularCupTrace_on_markedCoordinateSlice
    p f n depth hf g β a b J hp reps hReps χ hχσ hχτ hβ u x
      (TamePresentation.sigma (p ^ f) ^ TamePresentation.frobeniusPeriod M k) hu hx E hEval
  let z := continuousH1CupClassLifted (p := p ^ depth) (G := X)
    (E.symm (1, 0, 0)) (E.symm (0, 1, 0))
  have hz₀ : IsUnit (tr₀ z) := isUnit_markedScalarCup_trace_on_factorialPreimage
    p f n depth hf g β a b J hp hM k hJ reps hReps χ hχσ hχτ hβSeq
      u x E hu hx hEval tr₀ htr₀
  have hz : IsUnit (tr z) := isUnit_markedScalarCup_trace_on_factorialPreimage
    p f n depth hf g β a b J hp hM k hJ reps hReps χ hχσ hχτ hβSeq
      u x E hu hx hEval tr htr
  obtain ⟨c, hScale⟩ := exists_unit_multiple_of_trace_unit_values tr₀ tr htr₀ z hz₀ hz
  refine ⟨c, fun A B => ?_⟩
  rw [hScale]
  apply congrArg ((c : R) * ·)
  exact (hTrace (fun k δ => (A k).coeff δ) (fun k δ => (B k).coeff δ)).trans
    (orderedRegularTrace_eq_groupRing χ n c₀ Y hY A B)


/-- Reduction of the supplied actual regular cup is the unit multiple of the
original residual block form. Its coefficient reduction is the literal map
from the original prime-power ring; the model group, tame quotient, marked
chart and selected trace are unchanged. -/
theorem exists_modelRegularCup_residual_groupRingFormula
    (hp : 2 < p) (hDepth : 0 < depth) {M : ℕ} (hM : 0 < M) (k : ℕ)
    (hJ : J.toSubgroup = TamePresentation.stageKernel (p ^ f) M k)
    (reps : Δ → T) (hReps : Function.RightInverse reps (quotientProj J))
    (χ : Δ →* Rˣ)
    (hχσ : (χ (quotientProj J (TamePresentation.sigma (p ^ f))) : R) =
      PadicInt.toZModPow depth (g : ℤ_[p]))
    (hχτ : χ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ t : T, PadicInt.toZModPow depth (β t : ℤ_[p]) =
      (↑((χ (quotientProj J t))⁻¹) : R))
    (u : X) (x : Fin (n + 1) → X)
    (hu : u.val = tameSection p f n depth g β a b
      (TamePresentation.sigma (p ^ f) ^ TamePresentation.frobeniusPeriod M k))
    (hx : ∀ i, (x i).val = generator p f n depth g β a b (.inr i))
    (E : H ≃ₗ[R] (R × R × (Fin n → Δ → R)))
    (hEval : ∀ z, E z = (z (Additive.ofMul u), z (Additive.ofMul (x 0)),
      fun i δ => z (Additive.ofMul
        (MulAut.conjNormal (tameSection p f n depth g β a b (reps δ)) (x i.succ)))))
    (tr : continuousCohomologyZModPLifted (p ^ depth) X 2 →ₗ[R] R)
    (htr : Function.Injective tr) :
    let red := ZMod.castHom (dvd_pow_self p hDepth.ne') (ZMod p)
    let η₀ := (Units.map red.toMonoidHom).comp χ⁻¹
    let F := MonoidAlgebra.primePowerReduction hDepth Δ
    let σ := quotientProj J (TamePresentation.sigma (p ^ f))
    let τ := quotientProj J (TamePresentation.tau (p ^ f))
    let s := profinitePower σ π₂
    let t := profinitePower τ π₂
    let U := t ^ (p + 1)
    let V := s * t ^ a
    let W := s * t ^ b
    let Z := t ^ ((p + 1) / 2)
    let N := Nat.card (Subgroup.zpowers t ⊔ Subgroup.zpowers s : Subgroup Δ) * (p - 1)
    let i₀ := MonoidAlgebra.of (ZMod p) Δ
    let P₀ (v : Δ) := (N : ZMod p)⁻¹ • ∑ j ∈ Finset.range N,
      MonoidAlgebra.single (v ^ 2) (η₀ v : ZMod p) ^ j
    let c₀ := i₀ U + i₀ V * P₀ U + (i₀ W + i₀ Z) * P₀ V * P₀ U
    let q₀ := twistedGroupAlgebraStar (1 : Δ →* (ZMod p)ˣ) c₀
    let D₀ := twistedGroupAlgebraStar η₀ q₀ - q₀
    let pad₀ (A : Fin n → (ZMod p)[Δ]) (j : ℕ) :=
      if hj : j < n then A ⟨j, hj⟩ else 0
    let r (A : Fin n → R[Δ]) : H := E.symm (0, 0, fun k δ => (A k).coeff δ)
    ∃ c : (ZMod p)ˣ, ∀ A B : Fin n → R[Δ],
      red (tr (continuousH1CupClassLifted (p := p ^ depth) (G := X) (r A) (r B))) =
        (c : ZMod p) * ((if n % 2 = 0 then 0 else
          (pad₀ (fun k => F (A k)) 0 * D₀ *
            twistedGroupAlgebraStar η₀ (pad₀ (fun k => F (B k)) 0)).coeff 1) +
        ∑ j ∈ Finset.range (n / 2),
          (pad₀ (fun k => F (A k)) (n % 2 + 2 * j) *
              twistedGroupAlgebraStar η₀ (pad₀ (fun k => F (B k)) (n % 2 + 2 * j + 1)) -
            pad₀ (fun k => F (A k)) (n % 2 + 2 * j + 1) *
              twistedGroupAlgebraStar η₀ (pad₀ (fun k => F (B k)) (n % 2 + 2 * j))).coeff 1) := by
  intro red η₀ F σ τ s t U V W Z N i₀ P₀ c₀ q₀ D₀ pad₀ r
  let : Finite Δ := OpenNormalSubgroup.quotientFinite J
  let i := MonoidAlgebra.of R Δ
  let P (v : Δ) := (N : R)⁻¹ • ∑ j ∈ Finset.range N,
    MonoidAlgebra.single (v ^ 2) (↑((χ v)⁻¹) : R) ^ j
  let c₁ := i U + i V * P U + (i W + i Z) * P V * P U
  let q₁ := twistedGroupAlgebraStar (1 : Δ →* Rˣ) c₁
  let D := twistedGroupAlgebraStar χ⁻¹ q₁ - q₁
  have hTame : σ * τ * σ⁻¹ = τ ^ (p ^ f) := by
    change quotientProj J (TamePresentation.sigma (p ^ f)) *
      quotientProj J (TamePresentation.tau (p ^ f)) *
      (quotientProj J (TamePresentation.sigma (p ^ f)))⁻¹ =
        quotientProj J (TamePresentation.tau (p ^ f)) ^ (p ^ f)
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, TamePresentation.relation]
  have hD : F D = D₀ :=
    oddCup_integral_integer_skewKernel_reduction hp depth hDepth χ⁻¹ σ τ f hTame a b
  obtain ⟨c, hFormula⟩ := exists_integral_modelRegularCup_groupRingFormula
    p f n depth hf g β a b J hp hM k hJ reps hReps χ hχσ hχτ hβ u x hu hx E hEval tr htr
  refine ⟨Units.map red.toMonoidHom c, fun A B => ?_⟩
  rw [hFormula, map_mul]
  apply congrArg (red (c : R) * ·)
  have hReduction := regularBlocks_primePowerReduction hDepth χ⁻¹ n D A B
  dsimp only at hReduction
  rw [hD] at hReduction
  exact hReduction

end JannsenWingberg.FiniteExtensionModel
