/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.TameCupFaces
public import Nyll.JannsenWingberg.Cohomology.TameCupLift

/-! # The marking of the two scalar cup characters -/

public section

namespace JannsenWingberg.Model

open ProCGroups ProCGroups.ProC ProCGroups.Presentations ProCGroups.WreathProducts

variable (p : ℕ) [Fact p.Prime]

local notation "R" => ZMod (p ^ 1)
local notation "Tame" => TamePresentation.Carrier p

/-- The presentation quotient sends the relative tame section to the marked model section. -/
theorem fromRelativeFree_tameSection (h : ℤ_[p]ˣ) (t : Tame) :
    fromRelativeFree p h (relativeTameSection p t) = tameSection p h t := by
  have hs : (fromRelativeFree p h).comp (relativeTameSection p) = tameSection p h := by
    apply TamePresentation.hom_ext
    · change fromRelativeFree p h (relativeTameSection p (TamePresentation.sigma p)) = _
      rw [relativeTameSection_sigma, tameSection_frobenius]
      exact fromRelativeFree_mk p h _
    · change fromRelativeFree p h (relativeTameSection p (TamePresentation.tau p)) = _
      rw [relativeTameSection_tau, tameSection_inertia]
      exact fromRelativeFree_mk p h _
  exact DFunLike.congr_fun hs t

/-- One complete Frobenius period contributes one to every unramified carry. -/
theorem unramifiedCarry_frobenius_period (f : ℕ) (hf : 0 < f) (i : Fin f) :
    unramifiedCarry f (p ^ 1) (f : ZMod (f * p ^ 1)) i = 1 := by
  have hfp : f < f * p ^ 1 := by
    simpa only [Nat.mul_one] using
      Nat.mul_lt_mul_of_pos_left
        (show 1 < p ^ 1 by simpa only [pow_one] using (Fact.out : p.Prime).one_lt) hf
  rw [unramifiedCarry, ZMod.val_natCast_of_lt hfp, cyclicCarry,
    show i.val + f = i.val + f * 1 by rw [Nat.mul_one], Nat.add_mul_div_left _ _ hf,
    Nat.div_eq_of_lt i.isLt, zero_add, Nat.cast_one]

/-- Evaluation of the faces of the scalar determinant lift on the actual marked model
generators. The unramified character has value one on the Frobenius-period generator.
The cyclotomic character has value one on the marked cyclotomic generator. -/
theorem tamePreimage_scalarFaces_marking
    (h : ℤ_[p]ˣ) {f : ℕ} [NeZero (f * p ^ 1)] (hf : 0 < f)
    {T Δ : Type*} [Group T] [Group Δ] [MulAction T Δ]
    [TopologicalSpace T] [DiscreteTopology T]
    (q : Tame →ₜ* T) (κ : T →* Δ) (d : T →* Multiplicative (ZMod (f * p ^ 1)))
    (i : Δ → Fin f)
    (hi : ∀ t z, i (t⁻¹ • z) = unramifiedShift f (p ^ 1) (d t).toAdd (i z))
    (hds : d (q (TamePresentation.sigma p)) = Multiplicative.ofAdd 1)
    (ξ : Δ →* Rˣ) {half : R}
    [TopologicalSpace (PermutationalWreathProduct (Heisenberg half) Δ T)]
    (θ : RelativeFree p →ₜ* PermutationalWreathProduct (Heisenberg half) Δ T)
    (hSec : θ.comp (relativeTameSection p) = (unramifiedCarryWreathSection d i hi).comp q)
    (hZero : θ (relativeGenerator p .wildZero) =
      SemidirectProduct.inl (fun z => ⟨0, (ξ z : R), 0⟩))
    (hOne : θ (relativeGenerator p .wildOne) = 1) :
    let π := fromRelativeFree p h
    let X := ((κ.comp q.toMonoidHom).comp (tameProjection p h).toMonoidHom).ker
    ∀ (a b : X →ₜ* Multiplicative R),
      (∀ u : X.comap π.toMonoidHom,
        let x : X := ⟨π u.val, u.property⟩
        (a x).toAdd = ((θ u.val).left 1).first ∧ (b x).toAdd = ((θ u.val).left 1).second) →
      (∀ u : X, u.val = tameSection p h (TamePresentation.sigma p ^ f) →
        (a u).toAdd = 1 ∧ (b u).toAdd = 0) ∧
      (∀ x₀ : X, x₀.val = generator p h .wildZero → (a x₀).toAdd = 0 ∧ (b x₀).toAdd = 1) ∧
      ∀ (t : Tame) (x₁ : X),
        x₁.val = tameSection p h t * generator p h .wildOne * (tameSection p h t)⁻¹ →
        (a x₁).toAdd = 0 ∧ (b x₁).toAdd = 0 := by
  intro π X a b hFaces
  have hEval (x : X) (v : RelativeFree p) (hv : π v = x.val) :
      (a x).toAdd = ((θ v).left 1).first ∧ (b x).toAdd = ((θ v).left 1).second := by
    let w : X.comap π.toMonoidHom := ⟨v, by
      change π v ∈ X
      rw [hv]
      exact x.property⟩
    have he : (⟨π v, w.property⟩ : X) = x := Subtype.ext hv
    have hh := hFaces w
    change (a ⟨π v, w.property⟩).toAdd = ((θ v).left 1).first ∧
      (b ⟨π v, w.property⟩).toAdd = ((θ v).left 1).second at hh
    rwa [he] at hh
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    let t := TamePresentation.sigma p ^ f
    have hl : π (relativeTameSection p t) = u.val :=
      (fromRelativeFree_tameSection p h t).trans hu.symm
    have h := hEval u (relativeTameSection p t) hl
    have hCarry := DFunLike.congr_fun hSec t
    change θ (relativeTameSection p t) = unramifiedCarryWreathSection d i hi (q t) at hCarry
    rw [hCarry] at h
    have hdf : (d (q t)).toAdd = (f : ZMod (f * p ^ 1)) := by
      change (d (q (TamePresentation.sigma p ^ f))).toAdd = _
      rw [map_pow, map_pow, hds, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one]
    change (a u).toAdd = unramifiedCarry f (p ^ 1) (d (q t)).toAdd (i 1) ∧
      (b u).toAdd = 0 at h
    rwa [hdf, unramifiedCarry_frobenius_period p f hf (i 1)] at h
  · intro x hx
    have h := hEval x (relativeGenerator p .wildZero) hx.symm
    rw [hZero] at h
    change (a x).toAdd = 0 ∧ (b x).toAdd = (ξ 1 : R) at h
    rwa [map_one ξ, Units.val_one] at h
  · intro t x hx
    let v := relativeTameSection p t
    have hv : π v = tameSection p h t := fromRelativeFree_tameSection p h t
    have hl : π (v * relativeGenerator p .wildOne * v⁻¹) = x.val := by
      rw [map_mul, map_mul, map_inv, hv, hx]
      rfl
    have h := hEval x (v * relativeGenerator p .wildOne * v⁻¹) hl
    rw [map_mul, map_mul, hOne, mul_one, map_inv, mul_inv_cancel] at h
    exact h

end JannsenWingberg.Model
