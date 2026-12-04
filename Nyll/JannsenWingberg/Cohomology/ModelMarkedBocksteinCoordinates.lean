/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.ModelRegularMarkedBockstein
public import Nyll.JannsenWingberg.Cohomology.ModelCyclotomicBockstein
public import Nyll.JannsenWingberg.Cohomology.ModelMarkedTraceNormalization
public import Nyll.JannsenWingberg.Cohomology.ModelH2Trace
public import Nyll.JannsenWingberg.Cohomology.ModelCharacterCoordinates
public import Nyll.JannsenWingberg.Cohomology.ModelCharacterTrace
public import Nyll.JannsenWingberg.Cohomology.ModPBockstein
public import Nyll.JannsenWingberg.Lifting.CofinalRecognition
public import Nyll.JannsenWingberg.Tame.TameFiniteStages

/-! # The full Bockstein formula in the same marked model coordinates -/

public section

namespace JannsenWingberg.Model

open ClassFieldTower.Cohomology ClassFieldTower.ProP
open ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)

attribute [local instance] continuousH1ZModModule
attribute [local instance] instMarkedRegularBocksteinTopologicalGroup

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier p))

local notation "T" => TamePresentation.Carrier p
local notation "Δ" => T ⧸ (J : Subgroup T)
local notation "X" => (markedPreimage (tameProjection p h) J : Subgroup (Carrier p h))
local notation "H" => ContinuousH1ZMod (p := p) (G := X)
local notation "R" => ZMod p

/-- On a factorial tame stage, the Bockstein of every character equals the
Bockstein of its regular component in the same marked chart. The comparison
uses the constructed factorial trace and its injectivity. -/
theorem markedBockstein_eq_regularSlice (hp : 2 < p) [Finite Δ]
    {M : ℕ} (hM : 0 < M) (m : ℕ)
    (hJ : (J : Subgroup T) = TamePresentation.stageKernel p M m)
    (s : Δ → T) (hs : Function.RightInverse s (quotientProj J))
    (χ : Δ →* ℤ_[p]ˣ)
    (hχσ : χ (quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1)
    (u x₀ x₁ : X)
    (hu : u.1 = tameSection p h
      (TamePresentation.sigma p ^ TamePresentation.frobeniusPeriod M m))
    (hx₀ : x₀.1 = generator p h .wildZero) (hx₁ : x₁.1 = generator p h .wildOne)
    (E : H ≃ₗ[R] (R × R × (Δ → R)))
    (hEval : ∀ c, E c = (c (Additive.ofMul u), c (Additive.ofMul x₀),
      fun δ => c (Additive.ofMul (MulAut.conjNormal (tameSection p h (s δ)) x₁))))
    (a : H) :
    modPBockstein p a = modPBockstein p (E.symm (0, 0, (E a).2.2)) := by
  classical
  let : Fintype Δ := Fintype.ofFinite Δ
  let : CompactSpace X := isCompact_iff_compactSpace.mp
    (markedPreimage (tameProjection p h) J).toOpenSubgroup.isClosed.isCompact
  obtain ⟨u₀, y₀, y₁, E₀, tr₀, hu₀, hy₀, hy₁, htr₀, hE₀, hB₀⟩ :=
    exists_factorial_characterCoordinates_and_bocksteinTrace p h J hp hM m hJ
      s hs χ hχσ hχτ hh
  have huEq : u₀ = u := Subtype.ext (hu₀.trans hu.symm)
  have hx₀Eq : y₀ = x₀ := Subtype.ext (hy₀.trans hx₀.symm)
  have hx₁Eq : y₁ = x₁ := Subtype.ext (hy₁.trans hx₁.symm)
  have hChart (c : H) : E₀ c = E c := by
    rw [hE₀, hEval, huEq, hx₀Eq, hx₁Eq]
  let χR := (Units.map PadicInt.toZMod.toMonoidHom).comp χ
  have hTrace (c : H) : tr₀ (modPBockstein p c) = modelCharacterTrace χR (E c).2.2 :=
    (hB₀ c).trans (congrArg (fun z : R × R × (Δ → R) => modelCharacterTrace χR z.2.2)
      (hChart c))
  apply htr₀
  rw [hTrace, hTrace, E.apply_symm_apply]

/-- For the specified injective trace, one nonzero functional of the regular
coordinates computes the Bockstein of every character in the same marked chart.
It has the inverse cyclotomic covariance under left translation. -/
theorem exists_modelMarkedBocksteinFunctional (hp : 2 < p) [Finite Δ]
    {M : ℕ} (hM : 0 < M) (m : ℕ)
    (hJ : (J : Subgroup T) = TamePresentation.stageKernel p M m)
    (s : Δ → T) (hs : Function.RightInverse s (quotientProj J))
    (χ : Δ →* ℤ_[p]ˣ)
    (hχσ : χ (quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1)
    (u x₀ x₁ : X)
    (hu : u.1 = tameSection p h
      (TamePresentation.sigma p ^ TamePresentation.frobeniusPeriod M m))
    (hx₀ : x₀.1 = generator p h .wildZero) (hx₁ : x₁.1 = generator p h .wildOne)
    (E : H ≃ₗ[R] (R × R × (Δ → R)))
    (hEval : ∀ c, E c = (c (Additive.ofMul u), c (Additive.ofMul x₀),
      fun δ => c (Additive.ofMul (MulAut.conjNormal (tameSection p h (s δ)) x₁))))
    (tr : continuousCohomologyZModPLifted p X 2 →ₗ[R] R)
    (htr : Function.Injective tr) :
    let χR := (Units.map PadicInt.toZMod.toMonoidHom).comp χ
    ∃ β : Module.Dual R (Δ → R),
      (∀ a : H, tr (modPBockstein p a) = β (E a).2.2) ∧ β ≠ 0 ∧
      ∀ (g : Δ) (b : Δ → R),
        β (fun z => b (g⁻¹ * z)) = (↑((χR g)⁻¹) : R) * β b := by
  intro χR
  obtain ⟨β, hβ, hNonzero, hCovariance⟩ := exists_modelRegularBocksteinFunctional p h J hp
    s hs χ hχσ hχτ hh u x₀ x₁
    (TamePresentation.sigma p ^ TamePresentation.frobeniusPeriod M m)
    hu hx₀ hx₁ E hEval tr htr
  refine ⟨β, ?_, hNonzero, hCovariance⟩
  intro a
  have hClass := markedBockstein_eq_regularSlice p h J hp hM m hJ s hs χ hχσ hχτ hh
    u x₀ x₁ hu hx₀ hx₁ E hEval a
  exact (congrArg tr hClass).trans (hβ (E a).2.2).symm

end JannsenWingberg.Model


namespace JannsenWingberg.FiniteExtensionModel

open ClassFormation ClassFieldTower.Cohomology ClassFieldTower.ProP
open ProCGroups ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_eq_one_iff)

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime] (f n depth : ℕ) (hf : 0 < f)
variable (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f)))

local notation "T" => TamePresentation.Carrier (p ^ f)
local notation "Δ" => T ⧸ J.toSubgroup
local notation "R" => ZMod (p ^ depth)
local notation "R₂" => ZMod (p ^ (depth * 2))
local notation "π" => tameProjection p f n depth g β a b hf
local notation "sectionT" => tameSection p f n depth g β a b
local notation "X" => (markedPreimage π J : Subgroup (Carrier p f n depth g β a b))
local notation "H" => ContinuousH1ZMod (p := p ^ depth) (G := X)

/-- At a factorial stage carrying the actual square-depth tame character,
both marked scalar coordinates have zero integral Bockstein. Consequently the
Bockstein of every full-model character is the Bockstein of its regular slice
in the same selected chart. The scalar lift uses the original full model. -/
theorem integral_markedBockstein_eq_regularSlice
    (hp : 2 < p) {M : ℕ} (hM : 0 < M) (m : ℕ)
    (hJ : J.toSubgroup = TamePresentation.stageKernel (p ^ f) M m)
    (reps : Δ → T) (hReps : Function.RightInverse reps (quotientProj J))
    (χ : Δ →* Rˣ)
    (hχσ : (χ (quotientProj J (TamePresentation.sigma (p ^ f))) : R) =
      PadicInt.toZModPow depth (g : ℤ_[p]))
    (hχτ : χ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZModPow depth
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) : R) ^ j)
    (χ₂ : Δ →* R₂ˣ)
    (hχ₂σ : (χ₂ (quotientProj J (TamePresentation.sigma (p ^ f))) : R₂) =
      PadicInt.toZModPow (depth * 2) (g : ℤ_[p]))
    (hχ₂τ : χ₂ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ₂ : ∀ j : ℕ, PadicInt.toZModPow (depth * 2)
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ₂ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) : R₂) ^ j)
    (u : X) (x : Fin (n + 1) → X)
    (hu : u.val = sectionT
      (TamePresentation.sigma (p ^ f) ^ TamePresentation.frobeniusPeriod M m))
    (hx : ∀ i, (x i).val = generator p f n depth g β a b (.inr i))
    (E : H ≃ₗ[R] (R × R × (Fin n → Δ → R)))
    (hEval : ∀ c, E c = (c (Additive.ofMul u), c (Additive.ofMul (x 0)),
      fun i δ => c (Additive.ofMul
        (MulAut.conjNormal (sectionT (reps δ)) (x i.succ))))) :
    let Q : ℕ+ := ⟨p ^ depth, pow_pos (Fact.out : p.Prime).pos depth⟩
    let : CompactSpace X :=
      isCompact_iff_compactSpace.mp (markedPreimage π J).toOpenSubgroup.isClosed.isCompact
    (integralBockstein (G := X) Q (E.symm (1, 0, 0)) = 0) ∧
    (integralBockstein (G := X) Q (E.symm (0, 1, 0)) = 0) ∧
    ∀ c : H, integralBockstein (G := X) Q c =
      integralBockstein (G := X) Q (E.symm (0, 0, (E c).2.2)) := by
  intro Q instCompact
  let : Finite Δ := OpenNormalSubgroup.quotientFinite J
  obtain ⟨u₀, y, d, E₀, hu₀, hy, _, _, hEval₀, hν₀, hBν₀⟩ :=
    exists_factorial_integral_characterCoordinates p f n depth hf g β a b J
      hp hM m hJ reps hReps χ hχσ hχτ hβ
  have huu : u₀ = u := Subtype.ext (hu₀.trans hu.symm)
  have hyx : y = x := funext fun i => Subtype.ext ((hy i).trans (hx i).symm)
  have hCharts (c : H) : E₀ c = E c := by
    rw [hEval₀, hEval, huu, hyx]
  let ν₀ : H := (zHatReduction (Q : ℕ) Q.pos).comp d
  have hνChart : E ν₀ = (1, 0, 0) := (hCharts ν₀).symm.trans hν₀
  have hνIdent : ν₀ = E.symm (1, 0, 0) :=
    E.injective (hνChart.trans (E.apply_symm_apply _).symm)
  have hBν : integralBockstein (G := X) Q (E.symm (1, 0, 0)) = 0 := by
    rw [← hνIdent]
    exact hBν₀
  let κ := quotientProj J
  let K := (κ.comp π).toMonoidHom.ker
  obtain ⟨zK, wK, yK, hRed, hyK, hwZero, hwReg, hwAct, hwTame, _⟩ :=
    exists_cofinal_cyclotomic_character_integralBockstein_eq_zero
      p hp f n depth depth hf g β a b κ χ₂ hχ₂σ hχ₂τ hβ₂
  let inclusion : X →ₜ* K :=
    { toFun := fun z => ⟨z.val, MonoidHom.mem_ker.mpr (quotientProj_eq_one_iff.mpr z.property)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _ }
  let inclusionAdd : Additive X →ₜ+ Additive K :=
    ⟨inclusion.toMonoidHom.toAdditive, inclusion.continuous_toFun⟩
  let w : H := wK.comp inclusionAdd
  let z : ContinuousH1ZMod (p := (p ^ depth) ^ 2) (G := X) := zK.comp inclusionAdd
  have hxK (i : Fin (n + 1)) : inclusion (x i) = yK i :=
    Subtype.ext ((hx i).trans (hyK i).symm)
  have hw₀ : w (Additive.ofMul (x 0)) = 1 := by
    change wK (Additive.ofMul (inclusion (x 0))) = 1
    rw [hxK]
    exact hwZero
  have hwRegular (i : Fin n) (δ : Δ) :
      w (Additive.ofMul (MulAut.conjNormal (sectionT (reps δ)) (x i.succ))) = 0 := by
    have hConj : inclusion (MulAut.conjNormal (sectionT (reps δ)) (x i.succ)) =
        MulAut.conjNormal (sectionT (reps δ)) (inclusion (x i.succ)) := Subtype.ext rfl
    change wK (Additive.ofMul
      (inclusion (MulAut.conjNormal (sectionT (reps δ)) (x i.succ)))) = 0
    rw [hConj, hwAct, hxK, hwReg, mul_zero]
  have hwChart : E w = (0, 1, 0) := by
    rw [hEval]
    exact Prod.ext (hwTame _ (inclusion u) hu)
      (Prod.ext hw₀ (funext fun i => funext (hwRegular i)))
  have hwIdent : w = E.symm (0, 1, 0) :=
    E.injective (hwChart.trans (E.apply_symm_apply _).symm)
  have hBw : integralBockstein (G := X) Q (E.symm (0, 1, 0)) = 0 := by
    apply (exists_integralSquare_characterLift_iff_bockstein_eq_zero Q _).mp
    refine ⟨z, fun t => ?_⟩
    rw [← hwIdent]
    exact hRed (inclusionAdd t)
  refine ⟨hBν, hBw, fun c => ?_⟩
  have hDecomp : c = (E c).1 • E.symm (1, 0, 0) +
      (E c).2.1 • E.symm (0, 1, 0) + E.symm (0, 0, (E c).2.2) := by
    apply E.injective
    rw [map_add, map_add, map_smul, map_smul, E.apply_symm_apply,
      E.apply_symm_apply, E.apply_symm_apply]
    ext i δ <;> simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.smul_apply, Pi.add_apply,
      Pi.zero_apply, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  calc
    integralBockstein (G := X) Q c = integralBockstein (G := X) Q
        ((E c).1 • E.symm (1, 0, 0) + (E c).2.1 • E.symm (0, 1, 0) +
          E.symm (0, 0, (E c).2.2)) := congrArg (integralBockstein (G := X) Q) hDecomp
    _ = integralBockstein (G := X) Q (E.symm (0, 0, (E c).2.2)) := by
      have hνScalar := (integralBockstein_smul (G := X) Q (E c).1
        (E.symm (1, 0, 0))).trans
          ((congrArg (fun z => (show ZMod (Q : ℕ) from (E c).1) • z) hBν).trans
            (smul_zero _))
      have hwScalar := (integralBockstein_smul (G := X) Q (E c).2.1
        (E.symm (0, 1, 0))).trans
          ((congrArg (fun z => (show ZMod (Q : ℕ) from (E c).2.1) • z) hBw).trans
            (smul_zero _))
      have hPlane := (integralBockstein_add (G := X) Q
        ((E c).1 • E.symm (1, 0, 0)) ((E c).2.1 • E.symm (0, 1, 0))).trans
          ((congrArg₂ (fun z v => z + v) hνScalar hwScalar).trans (zero_add _))
      exact (integralBockstein_add (G := X) Q
        ((E c).1 • E.symm (1, 0, 0) + (E c).2.1 • E.symm (0, 1, 0))
        (E.symm (0, 0, (E c).2.2))).trans
          ((congrArg (fun z => z + integralBockstein (G := X) Q
            (E.symm (0, 0, (E c).2.2))) hPlane).trans (zero_add _))

/-- The specified injective trace and the original full chart determine a
surjective Bockstein functional on all regular profiles. The scalar plane is
killed by actual integral lifts, and the functional has the prescribed inverse
cyclotomic covariance. No trace or marked coordinate is replaced. -/
theorem exists_integral_modelMarkedBocksteinFunctional
    (hp : 2 < p) (hn : 0 < n) {M : ℕ} (hM : 0 < M) (m : ℕ)
    (hJ : J.toSubgroup = TamePresentation.stageKernel (p ^ f) M m)
    (reps : Δ → T) (hReps : Function.RightInverse reps (quotientProj J))
    (χ : Δ →* Rˣ)
    (hχσ : (χ (quotientProj J (TamePresentation.sigma (p ^ f))) : R) =
      PadicInt.toZModPow depth (g : ℤ_[p]))
    (hχτ : χ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZModPow depth
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) : R) ^ j)
    (χ₂ : Δ →* R₂ˣ)
    (hχ₂σ : (χ₂ (quotientProj J (TamePresentation.sigma (p ^ f))) : R₂) =
      PadicInt.toZModPow (depth * 2) (g : ℤ_[p]))
    (hχ₂τ : χ₂ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ₂ : ∀ j : ℕ, PadicInt.toZModPow (depth * 2)
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ₂ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) : R₂) ^ j)
    (u : X) (x : Fin (n + 1) → X)
    (hu : u.val = sectionT
      (TamePresentation.sigma (p ^ f) ^ TamePresentation.frobeniusPeriod M m))
    (hx : ∀ i, (x i).val = generator p f n depth g β a b (.inr i))
    (E : H ≃ₗ[R] (R × R × (Fin n → Δ → R)))
    (hEval : ∀ c, E c = (c (Additive.ofMul u), c (Additive.ofMul (x 0)),
      fun i δ => c (Additive.ofMul
        (MulAut.conjNormal (sectionT (reps δ)) (x i.succ)))))
    (tr : continuousCohomologyZModPLifted (p ^ depth) X 2 →ₗ[R] R)
    (htr : Function.Injective tr) :
    let Q : ℕ+ := ⟨p ^ depth, pow_pos (Fact.out : p.Prime).pos depth⟩
    let : CompactSpace X :=
      isCompact_iff_compactSpace.mp (markedPreimage π J).toOpenSubgroup.isClosed.isCompact
    ∃ B : Module.Dual R (Fin n → Δ → R),
      (∀ c : H, tr (integralBockstein (G := X) Q c) = B (E c).2.2) ∧
      Function.Surjective B ∧
      ∀ (δ : Δ) (A : Fin n → Δ → R),
        B (fun i z => A i (δ⁻¹ * z)) = (↑((χ δ)⁻¹) : R) * B A := by
  intro Q instCompact
  let : Finite Δ := OpenNormalSubgroup.quotientFinite J
  let : Fintype Δ := Fintype.ofFinite Δ
  obtain ⟨tr₀, htr₀, hTrace⟩ := exists_injective_modelH2_primePower_trace_on_tamePreimage
    p hp f n depth depth hf le_rfl g β a b J reps hReps χ hχσ hχτ hβ
  let z := continuousH1CupClassLifted (p := p ^ depth) (G := X)
    (E.symm (1, 0, 0)) (E.symm (0, 1, 0))
  have hz₀ : IsUnit (tr₀ z) := isUnit_markedScalarCup_trace_on_factorialPreimage
    p f n depth hf g β a b J hp hM m hJ reps hReps χ hχσ hχτ hβ
      u x E hu hx hEval tr₀ htr₀
  have hz : IsUnit (tr z) := isUnit_markedScalarCup_trace_on_factorialPreimage
    p f n depth hf g β a b J hp hM m hJ reps hReps χ hχσ hχτ hβ
      u x E hu hx hEval tr htr
  obtain ⟨c, hScale⟩ := exists_unit_multiple_of_trace_unit_values tr₀ tr htr₀ z hz₀ hz
  have regularSupplier := exists_integral_modelRegularBocksteinFunctional
    p f n depth hf g β a b J hp hn reps hReps χ u x
      (TamePresentation.sigma (p ^ f) ^ TamePresentation.frobeniusPeriod M m)
      hu hx E hEval tr c
  obtain ⟨B, hB, _, hSurj, hCov⟩ := regularSupplier (fun z l hl =>
    (hScale _).trans (congrArg ((c : R) * ·) (hTrace z l hl)))
  obtain ⟨_, _, hClass⟩ := integral_markedBockstein_eq_regularSlice
    p f n depth hf g β a b J hp hM m hJ reps hReps χ hχσ hχτ hβ
      χ₂ hχ₂σ hχ₂τ hβ₂ u x hu hx E hEval
  refine ⟨B, fun v => ?_, hSurj, hCov⟩
  exact (congrArg tr (hClass v)).trans (hB (E v).2.2).symm

end JannsenWingberg.FiniteExtensionModel
