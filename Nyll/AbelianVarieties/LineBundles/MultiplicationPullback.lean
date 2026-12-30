/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
import StacksFrontier.Algebra.QuadraticMap.CubeRelation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AbelianVarieties.LineBundles.Cube.Multiplication
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual

/-!
# Quadratic tensor powers of a symmetric line bundle

For an invertible sheaf invariant up to isomorphism under group inversion, this file identifies
its pullback by multiplication by an integer `n` with its tensor power of exponent `n * n`.
The group scheme is smooth, proper, geometrically connected, and commutative.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace AlgebraicGeometry.Scheme.Modules

open Stacks.QuadraticMap

private theorem symmetricLine {M N : Type*} [AddCommGroup M] [AddCommGroup N] (Q : M → N)
    (cube : ∀ x y z, Q (x + y + z) + Q x + Q y + Q z =
      Q (x + y) + Q (x + z) + Q (y + z))
    (x : M) (sym : Q (-x) = Q x) (n : ℤ) :
    Q (n • x) = (n * n) • Q x := by
  let E := fun m : ℤ => Q (m • x) - (m * m) • Q x
  have step (m : ℤ) : E (m + 1) = E m := by
    have sq : (m + 1) * (m + 1) = m * m + m + m + 1 := by ring
    dsimp only [E]
    rw [map_add_one_zsmul_of_cube cube, sym, sq]
    simp only [smul_add, add_smul, one_smul]
    abel
  apply sub_eq_zero.mp
  change E n = 0
  induction n using Int.induction_on with
  | zero => simp only [E, zero_smul, map_zero_of_cube cube, zero_mul, sub_self]
  | succ m ih => exact (step m).trans ih
  | pred m ih =>
    have h := step (-(m : ℤ) - 1)
    rw [sub_add_cancel] at h
    exact h.symm.trans ih

private noncomputable def lineClass {S : Scheme.{u}} {M : S.Modules}
    (line : IsInvertible M) : (Skeleton S.Modules)ˣ := by
  have unit : IsUnit (toSkeleton M) := by
    obtain ⟨P, _, e⟩ := line.exists_tensor_inverse
    have product := toSkeleton_eq_toSkeleton_iff.mpr e
    rw [Skeleton.toSkeleton_tensorObj, ← Skeleton.one_eq] at product
    exact IsUnit.of_mul_eq_one _ product
  exact unit.unit

/-- The class of the pullback by multiplication by n is the square multiple
of the original class. The unit group avoids any cancellation assumption on
the monoid of all sheaf classes. -/
theorem nonempty_pullback_zpow_iso_tensorPow_of_symmetric
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)]
    (hsm : Smooth t) (hpr : IsProper t) (hgc : GeometricallyConnected t)
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    (hsym : Nonempty ((Scheme.Modules.pullback ((𝟙 (Over.mk t))⁻¹).left).obj L ≅ L)) (n : ℤ) :
    Nonempty ((Scheme.Modules.pullback ((𝟙 (Over.mk t)) ^ n).left).obj L ≅
      L.tensorPow (n * n).toNat) := by
  let A := Over.mk t
  let Q : Additive (A ⟶ A) → Additive (Skeleton X.Modules)ˣ :=
    fun x => Additive.ofMul (lineClass (hL.pullback x.toMul.left))
  have cube (x y z : Additive (A ⟶ A)) :
      Q (x + y + z) + Q x + Q y + Q z = Q (x + y) + Q (x + z) + Q (y + z) := by
    have eq := toSkeleton_eq_toSkeleton_iff.mpr
      (nonempty_pullback_mul_mul_tensor_iso k t hsm hpr hgc L hL x.toMul y.toMul z.toMul)
    simp only [Skeleton.toSkeleton_tensorObj, ← mul_assoc] at eq
    apply Additive.toMul.injective
    apply Units.ext
    exact eq
  let x := Additive.ofMul (𝟙 A)
  have id : (Q x).toMul.val = toSkeleton L :=
    toSkeleton_eq_toSkeleton_iff.mpr ⟨(Scheme.Modules.pullbackId X).app L⟩
  have sym : Q (-x) = Q x := by
    apply Additive.toMul.injective
    apply Units.ext
    exact (toSkeleton_eq_toSkeleton_iff.mpr hsym).trans id.symm
  have line := symmetricLine Q cube x sym n
  have eq := congrArg (fun a : Additive (Skeleton X.Modules)ˣ => a.toMul.val) line
  change toSkeleton ((Scheme.Modules.pullback ((𝟙 A) ^ n).left).obj L) =
    ((Q x).toMul ^ (n * n)).val at eq
  rw [← Int.toNat_of_nonneg (mul_self_nonneg n), zpow_natCast, Units.val_pow_eq_pow_val, id] at eq
  exact toSkeleton_eq_toSkeleton_iff.mp (eq.trans (toSkeleton_tensorPow L _).symm)

end AlgebraicGeometry.Scheme.Modules
