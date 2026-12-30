/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.DivisionFactorFixedPoints

/-!
# The twisted count on the pullback of a division factor

The fixed points on each geometric fibre are empty or form a complete
copy of the finite label group. Summing over the fixed points of the
base recovers the full cardinality of the corresponding image fibre.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra ProCGroups
open ProCGroups.FullTateModule

namespace GoodReductionJacobian.RelativeGroupLaw.ConstantMultiplicationFactor

universe u

variable {R : Type u} [CommRing R] {J : Scheme.{u}} {f : J ⟶ Spec (.of R)}
variable {G : RelativeGroupLaw R f} {m : ℕ+} {C : Type u} [AddCommGroup C]
variable {π : G.schemeKer m ⟶ Spec (.of (Multiplicative C → R))}
variable (A : G.ConstantMultiplicationFactor m (Spec.algebraMap R (Multiplicative C → R)) π)

variable {X : Scheme.{u}} (j : X ⟶ J)

variable (hc : G.IsCommutative) (T : Type u) [Field T] [Algebra R T]

variable (s : torsionLevel (G.AlgPoints hc T) m →+ C)
variable (hs : ∀ x : torsionLevel (G.AlgPoints hc T) m,
  ((G.torsionLevelEquivAlgSchemeKerPoints hc T m x).val ≫ A.unitMap) ≫ A.unitIso.hom =
    constantDivisionSection R T (s x))
variable [Finite C] (hsurj : Function.Surjective s)
variable (σ : T →ₐ[R] T) (c : C)

local notation "M" => G.AlgPoints hc T

include hs hsurj in
/-- On a fixed fibre all sheets survive the twist precisely at the
common displacement class. -/
theorem nonempty_fixedSheetsEquiv {z : M} (hz : AlgPoints.map σ z = z)
    (o : divisionFiber m z) (a : C)
    (hd : ∀ x : divisionFiber m z, ∀ u : torsionLevel M m,
      u.val = AlgPoints.map σ x.val - x.val → s u = a) :
    Nonempty (A.fixedSheets hc T σ c z ≃ {_u : C // c = a}) := by
  obtain ⟨w, hw⟩ := hsurj c
  obtain ⟨e, _⟩ := A.exists_factorFiberEquiv hc T s hs hsurj o
  refine ⟨e.subtypeEquiv fun y => ?_⟩
  have h := A.factorTwist_eq_iff hc T s hs σ hz w hsurj o a hd y
  rw [Subtype.ext_iff, Subtype.ext_iff, A.factorTwist_val hc T s hs, hw] at h
  exact h

private def sigmaLabelEquiv {U : Type u} (δ : U → C) :
    (Σ x : U, {_l : C // c = δ x}) ≃ C × {x : U // δ x = c} where
  toFun y := (y.2.val, ⟨y.1, y.2.property.symm⟩)
  invFun z := ⟨z.2.val, z.1, z.2.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

local notation "B" => fixedBasePoints T (j ≫ f) σ

include hs hsurj in
/-- Fixed-point count on the actual twisted pullback. The original map
to the group is allowed to have nontrivial fibres. -/
theorem card_twistedPullbackPoints (δ : B → C)
    (ho : ∀ x : B, Nonempty (divisionFiber m (imagePoint j hc T x.val)))
    (hd : ∀ (x : B) (y : divisionFiber m (imagePoint j hc T x.val)) (w : torsionLevel M m),
      w.val = AlgPoints.map σ y.val - y.val → s w = δ x) :
    Nat.card (A.twistedPullbackPoints j T σ c) = Nat.card C * Nat.card {x : B // δ x = c} := by
  let e (x : B) := Classical.choice (A.nonempty_fixedSheetsEquiv hc T s hs hsurj σ c
    (imagePoint_fixed j hc T σ x) (Classical.choice (ho x)) (δ x) (hd x))
  let F := (A.twistedPullbackEquiv j hc T σ c).trans
    ((Equiv.sigmaCongrRight e).trans (sigmaLabelEquiv c δ))
  exact (Nat.card_congr F).trans (Nat.card_prod _ _)

end GoodReductionJacobian.RelativeGroupLaw.ConstantMultiplicationFactor
