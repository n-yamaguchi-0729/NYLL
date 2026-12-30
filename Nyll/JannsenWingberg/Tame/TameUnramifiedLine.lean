/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProP.ContinuousH1
public import Nyll.JannsenWingberg.Tame.TameCharacters
import Nyll.GaloisCohomology.ProfiniteIntegers.ProfiniteInteger

/-! # The unramified degree-one line of an open tame level -/

public section

namespace JannsenWingberg.TamePresentation

open ClassFieldTower.ProP ClassFormation ProCGroups

variable (p q : ℕ) [Fact p.Prime]

attribute [local instance] continuousH1ZModModule

/-- Evaluation at a normalized tame Frobenius generator identifies the degree-one
classes of an open tame level with its unramified scalar line. Every character is
a scalar multiple of its own normalized degree, so conjugation fixes the line. -/
theorem exists_unramifiedH1Equiv (hpq : p ∣ q) (J : OpenNormalSubgroup (Carrier q)) :
    ∃ (a : (J : Subgroup (Carrier q)))
      (e : ContinuousH1ZMod (p := p) (G := (J : Subgroup (Carrier q))) ≃ₗ[ZMod p] ZMod p),
      (∀ c, e c = c (Additive.ofMul a)) ∧
      (∀ t (x : (J : Subgroup (Carrier q))) (c : ContinuousH1ZMod (p := p)),
        c (Additive.ofMul (MulAut.conjNormal t x)) = c (Additive.ofMul x)) ∧
      (∀ (x : (J : Subgroup (Carrier q))), degree q x.val = 1 →
        ∀ c : ContinuousH1ZMod (p := p), c (Additive.ofMul x) = 0) := by
  let J₀ : Subgroup (Carrier q) := J
  let f := (degree q).comp (ProCGroups.ContinuousMonoidHom.subtype J₀)
  let D := f.toMonoidHom.range
  have hD : D.FiniteIndex := by
    let : J₀.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    change ((degree q).toMonoidHom.comp J₀.subtype).range.FiniteIndex
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    exact Subgroup.FiniteIndex.map_of_surjective J₀ (degree_surjective q)
  let A := D.toAddSubgroup'
  have hn : 0 < A.index := Nat.pos_of_ne_zero hD.index_ne_zero
  have hA := zHatAddSubgroup_eq_mulNat_range_of_index_ne_zero A hn.ne'
  let f₀ : J₀ →ₜ* Multiplicative ((zHatMulNat A.index).toAddMonoidHom.range) :=
    { toFun := fun j => Multiplicative.ofAdd
        ⟨(f j).toAdd, hA ▸ (show (f j).toAdd ∈ A from ⟨j, rfl⟩)⟩
      map_one' := Subtype.ext (congrArg Multiplicative.toAdd (map_one f))
      map_mul' := fun x y => Subtype.ext (congrArg Multiplicative.toAdd (map_mul f x y))
      continuous_toFun := f.continuous_toFun.subtype_mk _ }
  have hf₀ : Function.Surjective f₀ := by
    intro y
    have hy : y.toAdd.val ∈ A :=
      Eq.mpr (congrArg (fun B : AddSubgroup ZHat => y.toAdd.val ∈ B) hA) y.toAdd.property
    obtain ⟨x, hx⟩ := show Multiplicative.ofAdd y.toAdd.val ∈ D from hy
    exact ⟨x, Subtype.ext (congrArg Multiplicative.toAdd hx)⟩
  let d₀ := zHatDivide A.index hn
  let d : J₀ →ₜ* ZHatMul :=
    (⟨d₀.toAddMonoidHom.toMultiplicative, d₀.continuous_toFun⟩ : _ →ₜ* ZHatMul).comp f₀
  have hd : Function.Surjective d := (zHatMulNatRangeEquiv A.index hn).symm.surjective.comp hf₀
  obtain ⟨a, ha⟩ := hd (Multiplicative.ofAdd (1 : ZHat))
  let red : ZHatMul →ₜ* Multiplicative (ZMod p) :=
    ⟨(zHatReduction p (Fact.out : p.Prime).pos).toAddMonoidHom.toMultiplicative,
      (zHatReduction p (Fact.out : p.Prime).pos).continuous_toFun⟩
  let ν := h1OfCharacter (red.comp d)
  have hν (x : J₀) : ν (Additive.ofMul x) = (red (d x)).toAdd := rfl
  have hνa : ν (Additive.ofMul a) = 1 := by
    rw [hν, ha]
    exact zHatReduction_one ..
  let H := ContinuousH1ZMod (p := p) (G := J₀)
  let evAt (x : J₀) : H →ₗ[ZMod p] ZMod p :=
    ({ toFun := fun l : H => l (Additive.ofMul x)
       map_zero' := rfl
       map_add' := fun _ _ => rfl } : H →+ ZMod p).toZModLinearMap p
  let ev := evAt a
  have hev : Function.Surjective ev := by
    intro r
    refine ⟨r • ν, ?_⟩
    rw [map_smul]
    change r * ν (Additive.ofMul a) = r
    rw [hνa, mul_one]
  have hcard : Nat.card H = p :=
    (Nat.card_congr h1CharacterEquiv).trans (card_openSubgroup_characters p q hpq J.toOpenSubgroup)
  let : Finite H := Nat.finite_of_card_ne_zero (hcard ▸ (Fact.out : p.Prime).ne_zero)
  have hbij : Function.Bijective ev := hev.bijective_of_nat_card_le (by rw [hcard, Nat.card_zmod])
  have hscalar (c : H) : c = ev c • ν := by
    apply hbij.1
    rw [map_smul]
    change ev c = ev c * ν (Additive.ofMul a)
    rw [hνa, mul_one]
  refine ⟨a, LinearEquiv.ofBijective ev hbij, fun _ => rfl, ?_, ?_⟩
  · intro t x c
    have hfx : f (MulAut.conjNormal t x) = f x := by
      change degree q (t * (x : Carrier q) * t⁻¹) = degree q (x : Carrier q)
      rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
    have hdEq : d (MulAut.conjNormal t x) = d x :=
      congrArg (fun y : Multiplicative ((zHatMulNat A.index).toAddMonoidHom.range) =>
        Multiplicative.ofAdd (d₀ y.toAdd))
        (Subtype.ext (congrArg Multiplicative.toAdd hfx) : f₀ (MulAut.conjNormal t x) = f₀ x)
    have hνEq := (hν (MulAut.conjNormal t x)).trans
      ((congrArg (fun y => (red y).toAdd) hdEq).trans (hν x).symm)
    calc
      c (Additive.ofMul (MulAut.conjNormal t x)) =
          (ev c • ν) (Additive.ofMul (MulAut.conjNormal t x)) :=
        congrArg (fun l : H => l (Additive.ofMul (MulAut.conjNormal t x))) (hscalar c)
      _ = (ev c • ν) (Additive.ofMul x) := by
        change evAt (MulAut.conjNormal t x) (ev c • ν) = evAt x (ev c • ν)
        rw [map_smul, map_smul]
        exact congrArg ((ev c) • ·) hνEq
      _ = c (Additive.ofMul x) := congrArg (fun l : H => l (Additive.ofMul x)) (hscalar c).symm
  · intro x hx c
    have hfx : f₀ x = 1 := Subtype.ext (congrArg Multiplicative.toAdd hx)
    have hνx : ν (Additive.ofMul x) = 0 := by
      rw [hν]
      change (red (Multiplicative.ofAdd (d₀ (f₀ x).toAdd))).toAdd = 0
      rw [hfx]
      change (red (Multiplicative.ofAdd (d₀ 0))).toAdd = 0
      rw [map_zero, ofAdd_zero, map_one]
      rfl
    have h := congrArg (fun l : H => l (Additive.ofMul x)) (hscalar c)
    change c (Additive.ofMul x) = evAt x (ev c • ν) at h
    rw [map_smul, show evAt x ν = 0 from hνx, smul_zero] at h
    exact h

end JannsenWingberg.TamePresentation
