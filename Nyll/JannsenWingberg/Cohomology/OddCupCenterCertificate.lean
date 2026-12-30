/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RepresentationTheory.Maschke
public import Nyll.JannsenWingberg.Cohomology.OddCupFixedTwoSquares
public import Nyll.JannsenWingberg.Cohomology.OddCupTwoSquaresCertificate

/-! # Solving the corner certificate in the center of the dyadic ring -/

public section

open scoped MonoidAlgebra

namespace JannsenWingberg

/-- A central nilpotent of a semisimple ring is zero. Right multiplication by
it is injective on a complement to its kernel and preserves that complement
because it also acts there by left multiplication. -/
theorem isReduced_center_of_semisimple {A : Type*} [Ring A] [IsSemisimpleRing A] :
    IsReduced (Subring.center A) := by
  constructor
  intro x hx
  obtain ⟨m, hm⟩ := hx
  let u : A := x
  have hu : ∀ y : A, y * u = u * y := Subring.mem_center_iff.mp x.property
  have hm' : u ^ m = 0 := congrArg Subtype.val hm
  let f : A →ₗ[A] A :=
    { toFun := (· * u)
      map_add' := fun a b => add_mul a b u
      map_smul' := fun a b => by change (a * b) * u = a * (b * u); rw [mul_assoc] }
  let lattice : ComplementedLattice (Submodule A A) := inferInstance
  obtain ⟨N, hN⟩ := lattice.exists_isCompl f.ker
  have hElim (n : ℕ) {y : A} (hy : y ∈ N) (hz : u ^ n * y = 0) : y = 0 := by
    induction n generalizing y with
    | zero => rwa [pow_zero, one_mul] at hz
    | succ n ih =>
      have hy' : u * y ∈ N := N.smul_mem u hy
      have hz' : u ^ n * (u * y) = 0 := by rw [← mul_assoc, ← pow_succ, hz]
      have hKer : y ∈ f.ker := by
        change y * u = 0
        exact (hu y).trans (ih hy' hz')
      exact Submodule.disjoint_def.mp hN.disjoint _ hKer hy
  have hNz : N = ⊥ := by
    apply eq_bot_iff.mpr
    intro y hy
    exact (Submodule.mem_bot A).mpr (hElim m hy (by rw [hm', zero_mul]))
  have hTop : f.ker = ⊤ := by
    have ht := hN.sup_eq_top
    rwa [hNz, sup_bot_eq] at ht
  have hOne : (1 : A) ∈ f.ker := by rw [hTop]; trivial
  change (1 : A) * u = 0 at hOne
  exact Subtype.ext (by rwa [one_mul] at hOne)

variable {R G : Type*} [CommRing R] [Group G]

/-- Central squares of an anticommuting self-adjoint and skew-adjoint pair
give a projection on a fixed central factor. The two-squares equation is
solved in the reduced center, using the patched units on the whole ring. -/
theorem exists_twistedCupProjector_of_centerSquares_corner
    [Finite R[G]] [IsSemisimpleRing R[G]] (η : G →* Rˣ)
    (j u d : R[G]) (half : R) (hh : half + half = 1)
    (hj : IsIdempotentElem j) (hC : ∀ x : R[G], Commute j x)
    (hSj : twistedGroupAlgebraStar η j = j) (huj : u * j = u) (hdj : d * j = d)
    (hSu : twistedGroupAlgebraStar η u = u) (hSd : twistedGroupAlgebraStar η d = -d)
    (hud : u * d + d * u = 0)
    (hUU : ∀ x : R[G], Commute (u * u) x) (hDD : ∀ x : R[G], Commute (d * d) x)
    (hu : IsUnit (u + (1 - j))) (hd : IsUnit (d + (1 - j))) :
    ∃ e : R[G], e * j = e ∧ e * e = e ∧ e * d + d * twistedGroupAlgebraStar η e = d := by
  let A := R[G]
  let C := Subring.center A
  let : IsReduced C := isReduced_center_of_semisimple
  let S := twistedGroupAlgebraStar η
  let c := 1 - j
  have hUnit (x : C) (hx : IsUnit (x : A)) : IsUnit x := by
    have hi : Function.Injective (x * · : C → C) := by
      intro y z he
      apply Subtype.ext
      apply hx.mul_right_injective
      exact congrArg Subtype.val he
    obtain ⟨r, hr⟩ := Finite.injective_iff_surjective.mp hi 1
    exact .of_mul_eq_one r hr
  have hc : c ∈ C := C.sub_mem C.one_mem (Subring.mem_center_iff.mpr fun x => (hC x).eq.symm)
  let a : C := ⟨u * u + c, C.add_mem (Subring.mem_center_iff.mpr fun x => (hUU x).eq.symm) hc⟩
  let b : C := ⟨d * d + c, C.add_mem (Subring.mem_center_iff.mpr fun x => (hDD x).eq.symm) hc⟩
  have hcj : c * j = 0 := by change (1 - j) * j = 0; rw [sub_mul, one_mul, hj.eq, sub_self]
  have hcc : c * c = c := by change c * (1 - j) = c; rw [mul_sub, mul_one, hcj, sub_zero]
  have hPatch (x : A) (hx : x * j = x) : (x + c) * (x + c) = x * x + c := by
    have hxc : x * c = 0 := by change x * (1 - j) = 0; rw [mul_sub, mul_one, hx, sub_self]
    have hcx : c * x = 0 := (Subring.mem_center_iff.mp hc x).symm.trans hxc
    rw [add_mul, mul_add, mul_add, hxc, hcx, hcc, add_zero, zero_add]
  have ha : IsUnit a := hUnit a (by change IsUnit (u * u + c); rw [← hPatch u huj]; exact hu.mul hu)
  have hb : IsUnit b := hUnit b (by change IsUnit (d * d + c); rw [← hPatch d hdj]; exact hd.mul hd)
  have hTwo : IsUnit (2 : C) := by
    let r : C := ⟨algebraMap R A half, Subring.mem_center_iff.mpr fun x =>
      (Algebra.commutes half x).symm⟩
    apply IsUnit.of_mul_eq_one r
    apply Subtype.ext
    change (2 : A) * algebraMap R A half = 1
    rw [show (2 : A) = algebraMap R A 2 by simp only [map_ofNat], ← map_mul, two_mul, hh, map_one]
  have hS₁ : S 1 = 1 := by
    change twistedGroupAlgebraStar η 1 = 1
    rw [MonoidAlgebra.one_def, twistedGroupAlgebraStar_single, inv_one, map_one,
      Units.val_one, mul_one]
  have hSt (x : C) : S (x : A) ∈ C := by
    apply Subring.mem_center_iff.mpr
    intro y
    have hx := congrArg S (Subring.mem_center_iff.mp x.property (S y))
    change twistedGroupAlgebraStar η (S y * (x : A)) =
      twistedGroupAlgebraStar η ((x : A) * S y) at hx
    rw [twistedGroupAlgebraStar_mul, twistedGroupAlgebraStar_mul,
      show twistedGroupAlgebraStar η (S y) = y from twistedGroupAlgebraStar_involutive η y] at hx
    exact hx.symm
  let f : C →+* C :=
    { toFun := fun x => ⟨S (x : A), hSt x⟩
      map_zero' := Subtype.ext (map_zero S)
      map_one' := Subtype.ext hS₁
      map_add' := fun x y => Subtype.ext (map_add S (x : A) (y : A))
      map_mul' := fun x y => Subtype.ext (by
        change twistedGroupAlgebraStar η ((x : A) * (y : A)) = S (x : A) * S (y : A)
        rw [twistedGroupAlgebraStar_mul, Subring.mem_center_iff.mp (hSt x) (S (y : A))]) }
  have hSc : S c = c := by change S (1 - j) = 1 - j; rw [map_sub, hS₁, hSj]
  have hfa : f a = a := by
    apply Subtype.ext
    change twistedGroupAlgebraStar η (u * u + c) = u * u + c
    rw [map_add, twistedGroupAlgebraStar_mul, hSu, hSc]
  have hfb : f b = b := by
    apply Subtype.ext
    change twistedGroupAlgebraStar η (d * d + c) = d * d + c
    rw [map_add, twistedGroupAlgebraStar_mul, hSd, neg_mul_neg, hSc]
  obtain ⟨μ₀, ν₀, hμ₀, hν₀, hsum⟩ := exists_weighted_two_squares_fixed f a b ha hb hTwo hfa hfb
  let μ : A := μ₀
  let ν : A := ν₀
  have hμ (x : A) : Commute μ x := (Subring.mem_center_iff.mp μ₀.property x).symm
  have hν (x : A) : Commute ν x := (Subring.mem_center_iff.mp ν₀.property x).symm
  have hSμ : S μ = μ := congrArg Subtype.val hμ₀
  have hSν : S ν = ν := congrArg Subtype.val hν₀
  have hs := congrArg (fun z : C => (z : A) * j) hsum
  change ((u * u + c) * μ ^ 2 + (d * d + c) * ν ^ 2) * j = (1 : A) * j at hs
  have hPart (x z : A) (hx : x * j = x) (hZ : Commute z (x * x + c)) :
      ((x * x + c) * z ^ 2) * j = z ^ 2 * x ^ 2 := by
    rw [← (hZ.pow_left 2).eq, mul_assoc, add_mul, hcj, add_zero, mul_assoc x x j, hx, pow_two x]
  rw [add_mul, hPart u μ huj (hμ _), hPart d ν hdj (hν _), one_mul] at hs
  exact ⟨_, twistedCupProjector_of_centralTwoSquares_corner η j u d μ ν half hh hj hC hSj
    huj hdj hμ hν hSμ hSν hSu hSd hud hs⟩

end JannsenWingberg
