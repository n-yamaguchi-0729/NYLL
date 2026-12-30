/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.ModPBockstein

/-! # Exact cyclic square coefficients at every positive exponent

The concrete maps use multiplication, reduction and the ordinary cyclic carry.
The prime specialization is compared in the separate prime-comparison module.
-/

public section

namespace JannsenWingberg

open Topology

variable (n : ℕ+)

local notation "q" => (n : ℕ)

/-- Multiplication by n on integer representatives in the cyclic square coefficient. -/
def integralSquareInclusion : ZMod q →+ ZMod (q ^ 2) :=
  ZMod.lift q ⟨
    { toFun := fun a : ℤ => (q : ZMod (q ^ 2)) * (a : ZMod (q ^ 2))
      map_zero' := by rw [Int.cast_zero, mul_zero]
      map_add' := fun a b => by rw [Int.cast_add, mul_add] }, by
      change (q : ZMod (q ^ 2)) * ((q : ℤ) : ZMod (q ^ 2)) = 0
      rw [Int.cast_natCast, ← Nat.cast_mul, ← pow_two, ZMod.natCast_self]⟩

/-- The actual coefficient reduction from Z/n² to Z/n. -/
@[expose]
def integralSquareReduction : ZMod (q ^ 2) →+* ZMod q :=
  ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q)

/-- The carry of the standard cyclic representatives at exponent n. -/
@[expose]
def integralSquareCarry (a b : ZMod q) : ZMod q := (((a.val + b.val) / q : ℕ) : ZMod q)

/-- The inclusion multiplies ordinary residues by n. -/
theorem integralSquareInclusion_natCast (a : ℕ) :
    integralSquareInclusion n (a : ZMod q) = ((q * a : ℕ) : ZMod (q ^ 2)) := by
  rw [show (a : ZMod q) = ((a : ℤ) : ZMod q) by rw [Int.cast_natCast],
    integralSquareInclusion, ZMod.lift_coe]
  change (q : ZMod (q ^ 2)) * ((a : ℤ) : ZMod (q ^ 2)) = _
  rw [Int.cast_natCast, Nat.cast_mul]

private theorem integralSquareInclusion_val (a : ZMod q) :
    (integralSquareInclusion n a).val = q * a.val := by
  let : NeZero q := ⟨n.pos.ne'⟩
  let : NeZero (q ^ 2) := ⟨pow_ne_zero _ n.pos.ne'⟩
  have h : integralSquareInclusion n a = ((q * a.val : ℕ) : ZMod (q ^ 2)) :=
    (congrArg (integralSquareInclusion n) (ZMod.natCast_zmod_val a)).symm.trans
      (integralSquareInclusion_natCast n a.val)
  rw [h, ZMod.val_natCast]
  rw [Nat.mod_eq_of_lt (by
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_left a.val_lt n.pos)]

/-- Multiplication by n includes Z/n into the original Z/n² coefficient. -/
theorem integralSquareInclusion_injective : Function.Injective (integralSquareInclusion n) := by
  let : NeZero q := ⟨n.pos.ne'⟩
  intro a b h
  apply ZMod.val_injective q
  apply Nat.eq_of_mul_eq_mul_left n.pos
  simpa only [integralSquareInclusion_val] using congrArg ZMod.val h

/-- The original reduction of cyclic square coefficients is surjective. -/
theorem integralSquareReduction_surjective : Function.Surjective (integralSquareReduction n) := by
  let : NeZero q := ⟨n.pos.ne'⟩
  intro x
  exact ⟨(x.val : ZMod (q ^ 2)), (map_natCast (integralSquareReduction n) _).trans
    (ZMod.natCast_zmod_val x)⟩

/-- The original inclusion is exactly the kernel of the original reduction. -/
theorem integralSquareReduction_ker : (integralSquareReduction n).toAddMonoidHom.ker =
    (integralSquareInclusion n).range := by
  let : NeZero q := ⟨n.pos.ne'⟩
  let : NeZero (q ^ 2) := ⟨pow_ne_zero _ n.pos.ne'⟩
  ext x
  constructor
  · intro hx
    have hx₀ : integralSquareReduction n x = 0 := AddMonoidHom.mem_ker.mp hx
    have hxv : (x.val : ZMod q) = 0 := by
      simpa only [integralSquareReduction, ZMod.castHom_apply, ZMod.cast_eq_val] using hx₀
    obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hxv
    refine ⟨(m : ZMod q), ?_⟩
    rw [integralSquareInclusion_natCast, ← hm, ZMod.natCast_zmod_val]
  · rintro ⟨a, rfl⟩
    apply AddMonoidHom.mem_ker.mpr
    change integralSquareReduction n (integralSquareInclusion n a) = 0
    rw [← ZMod.natCast_zmod_val a, integralSquareInclusion_natCast, map_natCast, Nat.cast_mul,
      ZMod.natCast_self, zero_mul]

/-- The discrepancy from the standard representative lies continuously in Z/n. -/
theorem exists_integralSquare_discrepancy {X : Type*} [TopologicalSpace X]
    (a : C(X, ZMod q)) (f : C(X, ZMod (q ^ 2)))
    (hf : ∀ x, integralSquareReduction n (f x) = a x) :
    ∃ b : C(X, ZMod q), ∀ x, integralSquareInclusion n (b x) = f x - (a x).val := by
  let j := integralSquareInclusion n
  let r := integralSquareReduction n
  let s (x : ZMod q) : ZMod (q ^ 2) := x.val
  let d (x : X) := f x - s (a x)
  have hs (x : ZMod q) : r (s x) = x := by
    let : NeZero q := ⟨n.pos.ne'⟩
    exact (map_natCast r x.val).trans (ZMod.natCast_zmod_val x)
  have hd : Continuous d :=
    f.continuous.sub ((continuous_of_discreteTopology (f := s)).comp a.continuous)
  have hmem (x : X) : d x ∈ j.range := by
    apply (integralSquareReduction_ker n).le
    apply AddMonoidHom.mem_ker.mpr
    change r (f x - s (a x)) = 0
    rw [map_sub, hf, hs, sub_self]
  choose b hb using hmem
  have hj : IsClosedEmbedding j :=
    .of_continuous_injective_isClosedMap continuous_of_discreteTopology
      (integralSquareInclusion_injective n) (fun _ _ => isClosed_discrete _)
  have hbcont : Continuous b :=
    hj.isEmbedding.continuous_iff.mpr (hd.congr (fun x => (hb x).symm))
  exact ⟨⟨b, hbcont⟩, hb⟩

/-- The original cyclic carry is the boundary of the standard representatives. -/
theorem integralSquareInclusion_carry (a b : ZMod q) :
    integralSquareInclusion n (integralSquareCarry n a b) =
      (a.val : ZMod (q ^ 2)) + (b.val : ZMod (q ^ 2)) - ((a + b).val : ZMod (q ^ 2)) := by
  let : NeZero q := ⟨n.pos.ne'⟩
  unfold integralSquareCarry
  rw [integralSquareInclusion_natCast, ← Nat.cast_add, ZMod.val_add]
  have h := congrArg (Nat.cast : ℕ → ZMod (q ^ 2)) (Nat.mod_add_div (a.val + b.val) q)
  rw [Nat.cast_add] at h
  exact (eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact h))

/-- Associativity of the actual cyclic carry. -/
theorem integralSquareCarry_cocycle (a b c : ZMod q) :
    integralSquareCarry n a b + integralSquareCarry n (a + b) c =
      integralSquareCarry n b c + integralSquareCarry n a (b + c) := by
  apply integralSquareInclusion_injective n
  rw [map_add, map_add, integralSquareInclusion_carry, integralSquareInclusion_carry,
    integralSquareInclusion_carry, integralSquareInclusion_carry, add_assoc a b c]
  abel

/-- The original carry is normalized at zero. -/
theorem integralSquareCarry_zero (a : ZMod q) : integralSquareCarry n 0 a = 0 := by
  let : NeZero q := ⟨n.pos.ne'⟩
  unfold integralSquareCarry
  rw [ZMod.val_zero, zero_add, Nat.div_eq_of_lt a.val_lt, Nat.cast_zero]

end JannsenWingberg
