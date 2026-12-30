/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.DivisionFactorFiber

/-!
# Twisted Frobenius on a geometric division fibre

Apply the coefficient endomorphism to the actual quotient point and then
translate by the image of the negative torsion lift. Whether this point is
fixed depends only on the label of the lift and the common displacement of
division points above the original rational point.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra ProCGroups ProCGroups.FullTateModule

namespace GoodReductionJacobian.RelativeGroupLaw.ConstantMultiplicationFactor

universe u

variable {R : Type u} [CommRing R] {J : Scheme.{u}} {f : J ⟶ Spec (.of R)}
variable {G : RelativeGroupLaw R f} {m : ℕ+} {C : Type u} [AddCommGroup C]
variable {π : G.schemeKer m ⟶ Spec (.of (Multiplicative C → R))}
variable (A : G.ConstantMultiplicationFactor m (Spec.algebraMap R (Multiplicative C → R)) π)
variable (hc : G.IsCommutative) (T : Type u) [Field T] [Algebra R T]

local notation "M" => G.AlgPoints hc T
local notation "t" => Spec.algebraMap R T
local notation "Y" => SchemeHomOver t (A.r ≫ f)

variable (s : torsionLevel (G.AlgPoints hc T) m →+ C)
variable (hs : ∀ x : torsionLevel (G.AlgPoints hc T) m,
  ((G.torsionLevelEquivAlgSchemeKerPoints hc T m x).val ≫ A.unitMap) ≫ A.unitIso.hom =
    constantDivisionSection R T (s x))

variable {z : G.AlgPoints hc T}

variable (σ : T →ₐ[R] T) (hz : AlgPoints.map σ z = z)
variable (w : torsionLevel (G.AlgPoints hc T) m)

omit [AddCommGroup C] in
/-- Projection commutes with the coefficient action on the quotient. -/
theorem projectionPoint_mapPoint (y : Y) :
    A.projectionPoint hc T (AlgPoints.mapPoint σ y) =
      AlgPoints.map σ (A.projectionPoint hc T y) := by
  apply AlgPoints.toPoint_injective
  exact Subtype.ext (Category.assoc (Spec.map (CommRingCat.ofHom σ.toRingHom)) y.val A.r)

omit [AddCommGroup C] in
/-- Projection preserves the group law at every geometric point. -/
theorem projectionPoint_mul (x y : Y) :
    A.projectionPoint hc T (A.law.mul t x y) =
      A.projectionPoint hc T x + A.projectionPoint hc T y :=
  AlgPoints.toPoint_injective (A.isHom_r t x y)

/-- The twisted coefficient action on the geometric étale fibre uses
the negative torsion lift of the twist label. -/
def factorTwist (h : AlgPoints.map σ z = z) (u : torsionLevel M m) :
    A.factorFiber hc T z → A.factorFiber hc T z := fun y =>
  ⟨A.law.mul t (AlgPoints.mapPoint σ y.val) (A.factorPoint hc T (-u.val)), by
    rw [A.projectionPoint_mul, A.projectionPoint_mapPoint, y.property, h,
      A.projectionPoint_factorPoint, smul_neg,
      show (m : ℕ) • u.val = 0 from u.property, neg_zero, add_zero]⟩

/-- The action lifts to division representatives by the same formula. -/
def twistedDivisionPoint (h : AlgPoints.map σ z = z) (u : torsionLevel M m)
    (x : divisionFiber m z) : divisionFiber m z :=
  ⟨AlgPoints.map σ x.val - u.val, by
    rw [nsmul_sub, ← map_nsmul, x.property, h, show (m : ℕ) • u.val = 0 from u.property,
      sub_zero]⟩

omit [AddCommGroup C] in
/-- The representative formula computes the action on the actual fibre. -/
theorem factorTwist_divisionPoint (x : divisionFiber m z) :
    A.factorTwist hc T σ hz w (A.divisionPoint hc T x) =
      A.divisionPoint hc T (twistedDivisionPoint hc T σ hz w x) := by
  apply Subtype.ext
  change A.law.mul t (AlgPoints.mapPoint σ (A.factorPoint hc T x.val))
      (A.factorPoint hc T (-w.val)) =
    A.factorPoint hc T (AlgPoints.map σ x.val - w.val)
  rw [sub_eq_add_neg, A.factorPoint_add]
  apply congrArg (A.law.mul t · (A.factorPoint hc T (-w.val)))
  exact Subtype.ext (Category.assoc (Spec.map (CommRingCat.ofHom σ.toRingHom))
    (AlgPoints.toPoint x.val).val A.q.val).symm

include hs in
/-- A twisted fibre is fixed pointwise or has no fixed point. The former
case occurs exactly at the given connecting class. -/
theorem factorTwist_eq_iff [Finite C] (hsurj : Function.Surjective s)
    (o : divisionFiber m z) (a : C)
    (hd : ∀ x : divisionFiber m z, ∀ u : torsionLevel M m,
      u.val = AlgPoints.map σ x.val - x.val → s u = a)
    (y : A.factorFiber hc T z) : A.factorTwist hc T σ hz w y = y ↔ s w = a := by
  obtain ⟨x, rfl⟩ := A.divisionPoint_surjective hc T s hs hsurj o y
  let u : torsionLevel M m := ⟨AlgPoints.map σ x.val - x.val, by
    change (m : ℕ) • (AlgPoints.map σ x.val - x.val) = 0
    rw [nsmul_sub, ← map_nsmul, x.property, hz, sub_self]⟩
  have h : divisionDifference m (twistedDivisionPoint hc T σ hz w x) x = u - w := by
    apply Subtype.ext
    exact sub_right_comm (AlgPoints.map σ x.val) w.val x.val
  have h' : divisionDifference m x x = 0 := Subtype.ext (sub_self x.val)
  rw [A.factorTwist_divisionPoint, A.divisionPoint_eq_iff hc T s hs x, h, h',
    map_sub, hd x u rfl, map_zero, sub_eq_zero, eq_comm]

end GoodReductionJacobian.RelativeGroupLaw.ConstantMultiplicationFactor
