/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.DivisionFactorPoints

/-!
# Labels on every fibre of a finite étale multiplication factor

Translate the identification of the unit fibre by any one division point.
The result parametrizes all geometric sheets, and the label of another
division point is obtained by applying the original torsion quotient to
the difference.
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

omit [AddCommGroup C] in
/-- Addition on the original group induces the quotient law on its images. -/
theorem factorPoint_add (x y : M) :
    A.factorPoint hc T (x + y) =
      A.law.mul t (A.factorPoint hc T x) (A.factorPoint hc T y) :=
  A.isHom_q t (AlgPoints.toPoint x) (AlgPoints.toPoint y)

include hs in
/-- The geometric division fibre surjects onto the actual étale fibre.
The proof only needs surjectivity on the unit fibre and one division point. -/
theorem divisionPoint_surjective [Finite C] (hsurj : Function.Surjective s)
    (o : divisionFiber m z) :
    Function.Surjective (A.divisionPoint hc T (z := z)) := by
  let : Group Y := A.law.pointGroup t
  intro y
  let b := A.factorPoint hc T o.val
  have hb : A.projectionPoint hc T b = z :=
    (A.projectionPoint_factorPoint hc T o.val).trans o.property
  have hp : A.projectionPoint hc T (y.val / b) =
      A.projectionPoint hc T y.val - A.projectionPoint hc T b := by
    let : Group (SchemeHomOver t f) := G.pointGroup t
    apply AlgPoints.toPoint_injective
    rw [sub_eq_add_neg, div_eq_mul_inv]
    let p : Y →* SchemeHomOver t f := IsHom.pointMap A.isHom_r t
    exact (map_mul p y.val b⁻¹).trans (congrArg (p y.val * ·) (map_inv p b))
  rw [y.property, hb, sub_self] at hp
  obtain ⟨x, hx⟩ := A.exists_factorPoint_torsion hc T s hs hsurj _ hp
  have h : (m : ℕ) • (x.val + o.val) = z := by
    rw [nsmul_add, o.property, show (m : ℕ) • x.val = 0 from x.property, zero_add]
  refine ⟨⟨_, h⟩, Subtype.ext ?_⟩
  change A.factorPoint hc T (x.val + o.val) = y.val
  calc
    _ = A.factorPoint hc T x.val * b := A.factorPoint_add hc T _ _
    _ = y.val := by rw [hx, div_mul_cancel]

include hs in
/-- Two division points give the same étale point if and only if the
labels of their differences from the chosen origin agree. -/
theorem divisionPoint_eq_iff (o x y : divisionFiber m z) :
    A.divisionPoint hc T x = A.divisionPoint hc T y ↔
      s (divisionDifference m x o) = s (divisionDifference m y o) := by
  let : Group Y := A.law.pointGroup t
  have h (u : divisionFiber m z) :
      A.factorPoint hc T (divisionDifference m u o).val * A.factorPoint hc T o.val =
        (A.divisionPoint hc T u).val := by
    have hsum : (divisionDifference m u o).val + o.val = u.val := sub_add_cancel _ _
    exact (A.factorPoint_add hc T _ _).symm.trans (congrArg (A.factorPoint hc T) hsum)
  rw [Subtype.ext_iff, ← h x, ← h y, mul_left_inj]
  exact A.factorPoint_torsion_eq_iff hc T s hs _ _

include hs in
/-- The actual geometric fibre has a bijective coordinate in C, evaluated
on any division point by the original finite quotient. -/
theorem exists_factorFiberEquiv [Finite C] (hsurj : Function.Surjective s)
    (o : divisionFiber m z) :
    ∃ e : A.factorFiber hc T z ≃ C, ∀ x : divisionFiber m z,
      e (A.divisionPoint hc T x) = s (divisionDifference m x o) := by
  have h (c : C) : ∃ x : divisionFiber m z, s (divisionDifference m x o) = c := by
    obtain ⟨u, rfl⟩ := hsurj c
    have hu : (m : ℕ) • (u.val + o.val) = z := by
      rw [nsmul_add, o.property, show (m : ℕ) • u.val = 0 from u.property, zero_add]
    refine ⟨⟨_, hu⟩, congrArg s ?_⟩
    exact Subtype.ext (add_sub_cancel_right u.val o.val)
  let F := fun c => A.divisionPoint hc T (h c).choose
  have hF (c : C) (x : divisionFiber m z) :
      F c = A.divisionPoint hc T x ↔ c = s (divisionDifference m x o) :=
    (A.divisionPoint_eq_iff hc T s hs o _ _).trans (by rw [(h c).choose_spec])
  have hbij : Function.Bijective F := by
    constructor
    · intro a b hab
      exact ((hF a (h b).choose).mp hab).trans (h b).choose_spec
    · intro y
      obtain ⟨x, rfl⟩ := A.divisionPoint_surjective hc T s hs hsurj o y
      exact ⟨_, (hF _ x).mpr rfl⟩
  let e := Equiv.ofBijective F hbij
  refine ⟨e.symm, fun x => ?_⟩
  exact (hF _ x).mp (e.apply_symm_apply _)

end GoodReductionJacobian.RelativeGroupLaw.ConstantMultiplicationFactor
