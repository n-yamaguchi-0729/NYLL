/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.InitialTameStage
public import Nyll.JannsenWingberg.Arithmetic.MarkedPlane
public import Nyll.JannsenWingberg.Presentation.FiniteExtensionModelTame
public import Nyll.JannsenWingberg.Lifting.CofinalRecognition
public import Nyll.GaloisCohomology.ProfiniteIntegers.ProfiniteInteger
public import Nyll.ProCGroups.ProP.ContinuousH1

/-! # Invariance of the actual marked unramified model character -/

public section

noncomputable section

namespace JannsenWingberg.Model

open ClassFieldTower.ProP ClassFormation

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier p))

local notation "T" => TamePresentation.Carrier p
local notation "Δ" => T ⧸ (J : Subgroup T)
local notation "X" => (markedPreimage (tameProjection p h) J : Subgroup (Carrier p h))
local notation "H" => ContinuousH1ZMod (p := p) (G := X)
local notation "R" => ZMod p

/-- The unramified coordinate in the specified marked chart is invariant
under the original tame-section conjugation. It is the actual normalized
integral degree reduced modulo `p`, identified through the marked evaluations. -/
theorem markedUnramifiedCharacter_tame_conj
    {M : ℕ} (hM : 0 < M) (m : ℕ)
    (hJ : (J : Subgroup T) = TamePresentation.stageKernel p M m)
    (s : Δ → T) (u x₀ x₁ : X) (E : H ≃ₗ[R] (R × R × (Δ → R)))
    (hu : u.val = tameSection p h
      (TamePresentation.sigma p ^ TamePresentation.frobeniusPeriod M m))
    (hx₀ : x₀.val = generator p h .wildZero) (hx₁ : x₁.val = generator p h .wildOne)
    (hEval : ∀ c, E c = (c (Additive.ofMul u), c (Additive.ofMul x₀),
      fun δ => c (Additive.ofMul (MulAut.conjNormal (tameSection p h (s δ)) x₁))))
    (t : T) (x : X) :
    E.symm (1, 0, 0) (Additive.ofMul (MulAut.conjNormal (tameSection p h t) x)) =
      E.symm (1, 0, 0) (Additive.ofMul x) := by
  let f := TamePresentation.frobeniusPeriod M m
  have hf : 0 < f := TamePresentation.frobeniusPeriod_pos hM m
  have hDegree : ∃ d : (J : Subgroup T) →ₜ* ZHatMul,
      (∀ y : (J : Subgroup T), zHatMulNat f (d y).toAdd =
        (TamePresentation.degree p y.val).toAdd) ∧
      ∃ a : (J : Subgroup T), a.val = TamePresentation.sigma p ^ f ∧
        d a = Multiplicative.ofAdd (1 : ZHat) := by
    rw [hJ]
    exact TamePresentation.exists_stage_unramifiedDegree p hM m
  obtain ⟨d, hd, a, ha, hda⟩ := hDegree
  have hInvariant (v : T) (y : (J : Subgroup T)) : d (MulAut.conjNormal v y) = d y := by
    apply Multiplicative.toAdd.injective
    apply zHatMulNat_injective hf
    rw [hd, hd]
    apply congrArg Multiplicative.toAdd
    change TamePresentation.degree p (v * y.val * v⁻¹) = TamePresentation.degree p y.val
    rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
  let q : X →ₜ* (J : Subgroup T) :=
    ⟨((tameProjection p h).toMonoidHom.comp (X).subtype).codRestrict J (fun y => y.property),
      ((tameProjection p h).continuous_toFun.comp continuous_subtype_val).subtype_mk _⟩
  let d₀ : Additive X →ₜ+ ZHat := ⟨(d.comp q).toMonoidHom.toAdditive, (d.comp q).continuous_toFun⟩
  let red := zHatReduction p (Fact.out : p.Prime).pos
  let ν : H := red.comp d₀
  have hSection (v : T) : tameProjection p h (tameSection p h v) = v :=
    DFunLike.congr_fun (tameProjection_comp_tameSection p h) v
  have hqu : q u = a := by
    apply Subtype.ext
    change tameProjection p h u.val = a.val
    rw [hu, hSection, ha]
  have hνu : ν (Additive.ofMul u) = 1 := by
    change red (d (q u)).toAdd = 1
    rw [hqu, hda]
    exact zHatReduction_one _ _
  have hWild (y : X) (hy : tameProjection p h y.val = 1) : ν (Additive.ofMul y) = 0 := by
    change red (d (q y)).toAdd = 0
    rw [show q y = 1 from Subtype.ext hy, map_one]
    exact map_zero red
  have hν₀ : ν (Additive.ofMul x₀) = 0 := hWild x₀ (by rw [hx₀, tameProjection_wildZero])
  have hνRegular (δ : Δ) :
      ν (Additive.ofMul (MulAut.conjNormal (tameSection p h (s δ)) x₁)) = 0 := by
    apply hWild
    change tameProjection p h (tameSection p h (s δ) * x₁.val *
      (tameSection p h (s δ))⁻¹) = 1
    rw [map_mul, map_mul, map_inv, hx₁, tameProjection_wildOne, hSection,
      mul_one, mul_inv_cancel]
  have hA : E ν = (1, 0, 0) := by
    rw [hEval]
    exact Prod.ext hνu (Prod.ext hν₀ (funext hνRegular))
  have hIdent : ν = E.symm (1, 0, 0) := E.injective (hA.trans (E.apply_symm_apply _).symm)
  have hqConj : q (MulAut.conjNormal (tameSection p h t) x) = MulAut.conjNormal t (q x) := by
    apply Subtype.ext
    change tameProjection p h (tameSection p h t * x.val * (tameSection p h t)⁻¹) =
      t * tameProjection p h x.val * t⁻¹
    rw [map_mul, map_mul, map_inv, hSection]
  rw [← hIdent]
  change red (d (q (MulAut.conjNormal (tameSection p h t) x))).toAdd = red (d (q x)).toAdd
  rw [hqConj, hInvariant]

end JannsenWingberg.Model


namespace JannsenWingberg.FiniteExtensionModel

open ClassFieldTower.ProP ClassFormation
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime] (f n depth : ℕ) (hf : 0 < f)
variable (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f)))

local notation "T" => TamePresentation.Carrier (p ^ f)
local notation "Δ" => T ⧸ J.toSubgroup
local notation "R" => ZMod (p ^ depth)
local notation "π" => tameProjection p f n depth g β a b hf
local notation "sectionT" => tameSection p f n depth g β a b
local notation "X" => (markedPreimage π J : Subgroup (Carrier p f n depth g β a b))
local notation "H" => ContinuousH1ZMod (p := p ^ depth) (G := X)

/-- The original full-model unramified coordinate is the reduction of its
normalized integral degree. It is invariant under the actual tame section
at the original coefficient depth and with every original wild generator. -/
theorem integral_markedUnramifiedCharacter_tame_conj
    {M : ℕ} (hM : 0 < M) (m : ℕ)
    (hJ : J.toSubgroup = TamePresentation.stageKernel (p ^ f) M m)
    (reps : Δ → T) (u : X) (x : Fin (n + 1) → X)
    (E : H ≃ₗ[R] (R × R × (Fin n → Δ → R)))
    (hu : u.val = sectionT
      (TamePresentation.sigma (p ^ f) ^ TamePresentation.frobeniusPeriod M m))
    (hx : ∀ i, (x i).val = generator p f n depth g β a b (.inr i))
    (hEval : ∀ c, E c = (c (Additive.ofMul u), c (Additive.ofMul (x 0)),
      fun i δ => c (Additive.ofMul
        (MulAut.conjNormal (sectionT (reps δ)) (x i.succ)))))
    (t : T) (z : X) :
    E.symm (1, 0, 0) (Additive.ofMul (MulAut.conjNormal (sectionT t) z)) =
      E.symm (1, 0, 0) (Additive.ofMul z) := by
  let Q : ℕ+ := ⟨p ^ depth, pow_pos (Fact.out : p.Prime).pos depth⟩
  have hDiv : (Q : ℕ) ∣ (p ^ f) ^ depth := by
    change p ^ depth ∣ (p ^ f) ^ depth
    rw [← pow_mul]
    have hExponent : depth ≤ f * depth := calc
      depth = 1 * depth := (one_mul depth).symm
      _ ≤ f * depth := Nat.mul_le_mul_right depth hf
    exact pow_dvd_pow p hExponent
  obtain ⟨u₀, dMul, hu₀, hdu, hdWild, hdInv, _⟩ :=
    Arithmetic.exists_markedUnramifiedCoordinates (p ^ f) Q depth hDiv π sectionT
      (tameProjection_comp_tameSection p f n depth g β a b hf) hM m J hJ
  have huu : u₀ = u := Subtype.ext (hu₀.trans hu.symm)
  let d : Additive X →ₜ+ ZHat := ⟨dMul.toMonoidHom.toAdditive, dMul.continuous_toFun⟩
  let red := zHatReduction (Q : ℕ) Q.pos
  let ν : H := red.comp d
  have hνu : ν (Additive.ofMul u) = 1 := by
    change red (dMul u).toAdd = 1
    rw [← huu, hdu]
    exact zHatReduction_one _ _
  have hWild (y : X) (hy : π y.val = 1) : ν (Additive.ofMul y) = 0 := by
    change red (dMul y).toAdd = 0
    rw [hdWild y (MonoidHom.mem_ker.mpr hy)]
    exact map_zero red
  have hν₀ : ν (Additive.ofMul (x 0)) = 0 := hWild (x 0) (by
    rw [hx, tameProjection_wild])
  have hνRegular (i : Fin n) (δ : Δ) :
      ν (Additive.ofMul (MulAut.conjNormal (sectionT (reps δ)) (x i.succ))) = 0 := by
    apply hWild
    change π (sectionT (reps δ) * (x i.succ).val * (sectionT (reps δ))⁻¹) = 1
    rw [map_mul, map_mul, map_inv, hx, tameProjection_wild, mul_one, mul_inv_cancel]
  have hChart : E ν = (1, 0, 0) := by
    rw [hEval]
    exact Prod.ext hνu (Prod.ext hν₀ (funext fun i => funext (hνRegular i)))
  have hIdent : ν = E.symm (1, 0, 0) :=
    E.injective (hChart.trans (E.apply_symm_apply _).symm)
  rw [← hIdent]
  change red (dMul (MulAut.conjNormal (sectionT t) z)).toAdd = red (dMul z).toAdd
  rw [hdInv]

end JannsenWingberg.FiniteExtensionModel
