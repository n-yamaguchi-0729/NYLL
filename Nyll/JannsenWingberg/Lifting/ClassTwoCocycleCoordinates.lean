/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.FiniteScalarCentralLift
public import Nyll.JannsenWingberg.Cohomology.IntegralSquarePrimeComparison
public import Mathlib.Tactic.Group

/-! # Power and alternating commutator coordinates of the scalar test extension -/

public section

noncomputable section

namespace JannsenWingberg

open ClassFieldTower.Cohomology ClassFieldTower.ProP
open ClassFieldTower.ProP.FreeProPH2Cocycle
open scoped BigOperators commutatorElement

variable {p d : ℕ}

local notation "V" => Multiplicative (Fin d → ZMod p)

section CocyclePowers

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (z : trivialZModPCocyclesLifted p G 2)

private theorem cocycleSection_pow_left (g : G) (n : ℕ) :
    (((⟨0, g⟩ : H2CocycleExtension z) ^ n).left).down =
      ∑ k ∈ Finset.range n, (normalizedCocycle z (g ^ k) g).down := by
  let x : H2CocycleExtension z := ⟨0, g⟩
  change ((x ^ n).left).down = _
  induction n with
  | zero => rw [pow_zero, Finset.sum_range_zero]; rfl
  | succ k ih =>
    rw [pow_succ, Finset.sum_range_succ]
    have hRight : (x ^ k).right = g ^ k := map_pow (H2CocycleExtension.projection z) x k
    change ((x ^ k).left).down + 0 + (normalizedCocycle z (x ^ k).right g).down = _
    rw [add_zero, hRight, ih]

private theorem cocycleSection_commutator (g h : G) (hgh : Commute g h) :
    ⁅(⟨0, g⟩ : H2CocycleExtension z), (⟨0, h⟩ : H2CocycleExtension z)⁆ =
      ⟨normalizedCocycle z g h - normalizedCocycle z h g, 1⟩ := by
  let x : H2CocycleExtension z := ⟨0, g⟩
  let y : H2CocycleExtension z := ⟨0, h⟩
  let c : H2CocycleExtension z := ⟨normalizedCocycle z g h - normalizedCocycle z h g, 1⟩
  have hxy : x * y = c * (y * x) := by
    apply H2CocycleExtension.ext
    · change 0 + 0 + normalizedCocycle z g h =
        normalizedCocycle z g h - normalizedCocycle z h g +
          (0 + 0 + normalizedCocycle z h g) + normalizedCocycle z 1 (h * g)
      rw [normalizedCocycle_one_left]
      abel
    · change g * h = 1 * (h * g)
      rw [one_mul, hgh.eq]
  change ⁅x, y⁆ = c
  calc
    ⁅x, y⁆ = (x * y) * (y * x)⁻¹ := by rw [commutatorElement_def]; group
    _ = c := by rw [hxy, mul_inv_cancel_right]

end CocyclePowers

/-- The standard basis vector in the cyclic-coefficient coordinate base. -/
@[expose] def finiteClassTwoBasis (i : Fin d) : V :=
  Multiplicative.ofAdd (Pi.single i 1)

private theorem basisCoordinate_pow (i j : Fin d) (k : ℕ) :
    finiteCoordinateCharacter (p := p) j (Additive.ofMul (finiteClassTwoBasis i ^ k)) =
      if j = i then (k : ZMod p) else 0 := by
  rw [finiteCoordinateCharacter_apply]
  change ((finiteClassTwoBasis (p := p) i ^ k).toAdd) j = _
  rw [toAdd_pow]
  change k • ((Pi.single i (1 : ZMod p) : Fin d → ZMod p) j) = _
  by_cases hj : j = i
  · subst j
    rw [Pi.single_eq_same, nsmul_eq_mul, mul_one, ite_eq_left rfl]
  · rw [Pi.single_eq_of_ne hj, nsmul_zero, ite_eq_right hj]

/-- The finite coordinate quotient is killed by the coefficient modulus. -/
theorem finiteCoordinateQuotient_pow (v : V) : v ^ p = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one]
  funext j
  change p • (v.toAdd j) = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

section Integral

variable (Q : ℕ+)
local notation "VQ" => Multiplicative (Fin d → ZMod (Q : ℕ))

/-- The actual scalar test cocycle at a positive exponent, with the same
coordinate characters and ordered carry and commutator coefficients. -/
noncomputable def integralFiniteClassTwoCocycle
    (b : Fin d → ZMod (Q : ℕ)) (c : Fin d → Fin d → ZMod (Q : ℕ)) :
    trivialZModPCocyclesLifted (Q : ℕ) VQ 2 :=
  integralCupBocksteinCocycle Q finiteCoordinateCharacter (fun k : Fin d × Fin d =>
    finiteCoordinateCharacter k.2) (fun k => finiteCoordinateCharacter k.1) b
      (fun k => if k.1 < k.2 then -c k.1 k.2 else 0)

/-- The positive-exponent test cocycle has the original cyclic carries and
signed ordered coordinate products. -/
theorem normalizedCocycle_integralFiniteClassTwoCocycle
    (b : Fin d → ZMod (Q : ℕ)) (c : Fin d → Fin d → ZMod (Q : ℕ)) (v w : VQ) :
    let a (i : Fin d) (x : VQ) :=
      finiteCoordinateCharacter (p := (Q : ℕ)) i (Additive.ofMul x)
    (normalizedCocycle (integralFiniteClassTwoCocycle Q b c) v w).down =
      (∑ i, b i * integralSquareCarry Q (a i v) (a i w)) +
        ∑ k : Fin d × Fin d, (if k.1 < k.2 then -c k.1 k.2 else 0) * (a k.2 v * a k.1 w) := by
  intro a
  rw [integralFiniteClassTwoCocycle, normalizedCocycle_integralCupBocksteinCocycle]

private theorem integralCarry_zero_right (x : ZMod (Q : ℕ)) :
    integralSquareCarry Q x 0 = 0 := by
  let : NeZero (Q : ℕ) := ⟨Q.pos.ne'⟩
  rw [integralSquareCarry, ZMod.val_zero, add_zero, Nat.div_eq_of_lt x.val_lt, Nat.cast_zero]

private theorem normalizedCocycle_basis_pow_of_integral_coordinates
    (z : trivialZModPCocyclesLifted (Q : ℕ) VQ 2)
    (b : Fin d → ZMod (Q : ℕ)) (c : Fin d → Fin d → ZMod (Q : ℕ))
    (hz : ∀ v w : VQ,
      let a (i : Fin d) (x : VQ) :=
        finiteCoordinateCharacter (p := (Q : ℕ)) i (Additive.ofMul x)
      (normalizedCocycle z v w).down =
        (∑ i, b i * integralSquareCarry Q (a i v) (a i w)) +
          ∑ k : Fin d × Fin d, (if k.1 < k.2 then -c k.1 k.2 else 0) * (a k.2 v * a k.1 w))
    (i j : Fin d) (a k : ℕ) :
    (normalizedCocycle z
      (finiteClassTwoBasis i ^ a) (finiteClassTwoBasis j ^ k)).down =
      (if i = j then b i * integralSquareCarry Q (a : ZMod (Q : ℕ)) (k : ZMod (Q : ℕ))
        else 0) +
        (if j < i then -c j i * ((a : ZMod (Q : ℕ)) * (k : ZMod (Q : ℕ))) else 0) := by
  rw [hz]
  simp only [basisCoordinate_pow]
  congr 1
  · rw [Fintype.sum_eq_single i]
    · by_cases h : i = j
      · subst j; simp only [ite_true]
      · simp only [ite_true, ite_eq_right h, integralCarry_zero_right, mul_zero]
    · intro l hl
      rw [ite_eq_right hl, integralSquareCarry_zero, mul_zero]
  · rw [Fintype.sum_eq_single (j, i)]
    · by_cases h : j < i
      · simp only [ite_eq_left h, ite_true]
      · simp only [ite_eq_right h, ite_true, zero_mul]
    · intro l hl
      by_cases h : l.2 = i
      · have h' : l.1 ≠ j := fun eq => hl (Prod.ext eq h)
        simp only [ite_eq_right h', mul_zero]
      · simp only [ite_eq_right h, zero_mul, mul_zero]

private theorem integralCarry_natCast_one (n : ℕ) (hn : n < (Q : ℕ)) :
    integralSquareCarry Q (n : ZMod (Q : ℕ)) 1 =
      if n = (Q : ℕ) - 1 then 1 else 0 := by
  let : NeZero (Q : ℕ) := ⟨Q.pos.ne'⟩
  by_cases hQ : (Q : ℕ) = 1
  · let : Subsingleton (ZMod (Q : ℕ)) := ZMod.subsingleton_iff.mpr hQ
    exact Subsingleton.elim _ _
  have hLast : (Q : ℕ) - 1 + 1 = (Q : ℕ) := Nat.sub_add_cancel Q.pos
  rw [integralSquareCarry, ZMod.val_natCast, Nat.mod_eq_of_lt hn, ZMod.val_one'' hQ]
  by_cases he : n = (Q : ℕ) - 1
  · rw [ite_eq_left he, he, hLast, Nat.div_self Q.pos, Nat.cast_one]
  · have hn' : n + 1 < (Q : ℕ) := by omega
    rw [ite_eq_right he, Nat.div_eq_of_lt hn', Nat.cast_zero]

private theorem cocycle_basis_power_of_integral_coordinates
    (z : trivialZModPCocyclesLifted (Q : ℕ) VQ 2)
    (b : Fin d → ZMod (Q : ℕ)) (c : Fin d → Fin d → ZMod (Q : ℕ))
    (hz : ∀ (i j : Fin d) (a k : ℕ),
      (normalizedCocycle z (finiteClassTwoBasis i ^ a) (finiteClassTwoBasis j ^ k)).down =
        (if i = j then b i * integralSquareCarry Q (a : ZMod (Q : ℕ)) (k : ZMod (Q : ℕ))
          else 0) +
          (if j < i then -c j i * ((a : ZMod (Q : ℕ)) * (k : ZMod (Q : ℕ))) else 0))
    (i : Fin d) :
    (⟨0, finiteClassTwoBasis i⟩ : H2CocycleExtension z) ^ (Q : ℕ) =
      ⟨ULift.up (b i), 1⟩ := by
  let v := finiteClassTwoBasis (p := (Q : ℕ)) i
  let x : H2CocycleExtension z := ⟨0, v⟩
  apply H2CocycleExtension.ext
  · apply ULift.ext
    change (x ^ (Q : ℕ)).left.down = b i
    rw [cocycleSection_pow_left]
    have hVal (n : ℕ) (hn : n ∈ Finset.range (Q : ℕ)) :
        (normalizedCocycle z (v ^ n) v).down = if n = (Q : ℕ) - 1 then b i else 0 := by
      have he := hz i i n 1
      rw [pow_one, ite_eq_left rfl, ite_eq_right (lt_irrefl i), add_zero, Nat.cast_one] at he
      change (normalizedCocycle z
        (finiteClassTwoBasis i ^ n) (finiteClassTwoBasis i)).down = _
      rw [he, integralCarry_natCast_one Q n (Finset.mem_range.mp hn)]
      split <;> simp only [mul_one, mul_zero]
    rw [Finset.sum_congr rfl hVal, Finset.sum_eq_single ((Q : ℕ) - 1)]
    · rw [ite_eq_left rfl]
    · intro n _ h
      rw [ite_eq_right h]
    · intro h
      exact (h (Finset.mem_range.mpr (Nat.sub_lt Q.pos Nat.zero_lt_one))).elim
  · change (x ^ (Q : ℕ)).right = 1
    have hRight : (x ^ (Q : ℕ)).right = v ^ (Q : ℕ) :=
      map_pow (H2CocycleExtension.projection z) x (Q : ℕ)
    rw [hRight]
    exact finiteCoordinateQuotient_pow v

private theorem cocycle_basis_commutator_of_integral_coordinates
    (z : trivialZModPCocyclesLifted (Q : ℕ) VQ 2)
    (b : Fin d → ZMod (Q : ℕ)) (c : Fin d → Fin d → ZMod (Q : ℕ))
    (hz : ∀ (i j : Fin d) (a k : ℕ),
      (normalizedCocycle z (finiteClassTwoBasis i ^ a) (finiteClassTwoBasis j ^ k)).down =
        (if i = j then b i * integralSquareCarry Q (a : ZMod (Q : ℕ)) (k : ZMod (Q : ℕ))
          else 0) +
          (if j < i then -c j i * ((a : ZMod (Q : ℕ)) * (k : ZMod (Q : ℕ))) else 0))
    {i j : Fin d} (h : i < j) :
    ⁅(⟨0, finiteClassTwoBasis i⟩ : H2CocycleExtension z),
      (⟨0, finiteClassTwoBasis j⟩ : H2CocycleExtension z)⁆ =
        ⟨ULift.up (c i j), 1⟩ := by
  have hi : Commute (finiteClassTwoBasis (p := (Q : ℕ)) i) (finiteClassTwoBasis j) :=
    mul_comm _ _
  rw [cocycleSection_commutator _ _ _ hi]
  apply H2CocycleExtension.ext
  · apply ULift.ext
    have hEval (a k : Fin d) :
        (normalizedCocycle z
          (finiteClassTwoBasis a) (finiteClassTwoBasis k)).down =
          (if a = k then b a * integralSquareCarry Q 1 1 else 0) +
            (if k < a then -c k a else 0) := by
      have he := hz a k 1 1
      simpa only [pow_one, Nat.cast_one, mul_one] using he
    change (normalizedCocycle z
      (finiteClassTwoBasis i) (finiteClassTwoBasis j)).down -
      (normalizedCocycle z
        (finiteClassTwoBasis j) (finiteClassTwoBasis i)).down = c i j
    rw [hEval, hEval, ite_eq_right (ne_of_lt h), ite_eq_right (not_lt_of_ge h.le),
      ite_eq_right (ne_of_gt h), ite_eq_left h, add_zero, zero_add, zero_sub, neg_neg]
  · rfl

/-- Basis-power evaluation at positive Q isolates the actual cyclic carry
and the one ordered commutator coefficient. -/
theorem normalizedCocycle_integralFiniteClassTwoCocycle_basis_pow
    (b : Fin d → ZMod (Q : ℕ)) (c : Fin d → Fin d → ZMod (Q : ℕ))
    (i j : Fin d) (a k : ℕ) :
    (normalizedCocycle (integralFiniteClassTwoCocycle Q b c)
      (finiteClassTwoBasis i ^ a) (finiteClassTwoBasis j ^ k)).down =
      (if i = j then b i * integralSquareCarry Q (a : ZMod (Q : ℕ)) (k : ZMod (Q : ℕ))
        else 0) +
        (if j < i then -c j i * ((a : ZMod (Q : ℕ)) * (k : ZMod (Q : ℕ))) else 0) :=
  normalizedCocycle_basis_pow_of_integral_coordinates Q _ b c
    (normalizedCocycle_integralFiniteClassTwoCocycle Q b c) i j a k

/-- The Qth power of the original standard lift is the prescribed carry coefficient. -/
theorem integralFiniteClassTwoCocycle_basis_power
    (b : Fin d → ZMod (Q : ℕ)) (c : Fin d → Fin d → ZMod (Q : ℕ)) (i : Fin d) :
    (⟨0, finiteClassTwoBasis i⟩ :
      H2CocycleExtension (integralFiniteClassTwoCocycle Q b c)) ^ (Q : ℕ) =
        ⟨ULift.up (b i), 1⟩ :=
  cocycle_basis_power_of_integral_coordinates Q _ b c
    (normalizedCocycle_integralFiniteClassTwoCocycle_basis_pow Q b c) i

/-- Increasing standard lifts have exactly the prescribed commutator
coefficient over the same positive cyclic ring. -/
theorem integralFiniteClassTwoCocycle_basis_commutator
    (b : Fin d → ZMod (Q : ℕ)) (c : Fin d → Fin d → ZMod (Q : ℕ))
    {i j : Fin d} (h : i < j) :
    ⁅(⟨0, finiteClassTwoBasis i⟩ : H2CocycleExtension (integralFiniteClassTwoCocycle Q b c)),
      (⟨0, finiteClassTwoBasis j⟩ : H2CocycleExtension (integralFiniteClassTwoCocycle Q b c))⁆ =
        ⟨ULift.up (c i j), 1⟩ :=
  cocycle_basis_commutator_of_integral_coordinates Q _ b c
    (normalizedCocycle_integralFiniteClassTwoCocycle_basis_pow Q b c) h

end Integral

variable [Fact p.Prime]

/-- The original prime-coefficient test cocycle, with its original chosen representative. -/
def finiteClassTwoCocycle (b : Fin d → ZMod p) (c : Fin d → Fin d → ZMod p) :
    trivialZModPCocyclesLifted p V 2 :=
  cupBocksteinCocycle finiteCoordinateCharacter (fun k : Fin d × Fin d =>
    finiteCoordinateCharacter k.2) (fun k => finiteCoordinateCharacter k.1) b
      (fun k => if k.1 < k.2 then -c k.1 k.2 else 0)

/-- The original test cocycle is the sum of coordinate carries and signed ordered products. -/
theorem normalizedCocycle_finiteClassTwoCocycle
    (b : Fin d → ZMod p) (c : Fin d → Fin d → ZMod p) (v w : V) :
    let a (i : Fin d) (x : V) := finiteCoordinateCharacter (p := p) i (Additive.ofMul x)
    (normalizedCocycle (finiteClassTwoCocycle b c) v w).down =
      (∑ i, b i * modPSquareCarry p (a i v) (a i w)) +
        ∑ k : Fin d × Fin d, (if k.1 < k.2 then -c k.1 k.2 else 0) * (a k.2 v * a k.1 w) := by
  intro a
  rw [finiteClassTwoCocycle, normalizedCocycle_cupBocksteinCocycle]

/-- The prime test cocycle uses the same basis calculation and the exact
comparison of the original and integral carries. -/
theorem normalizedCocycle_finiteClassTwoCocycle_basis_pow
    (b : Fin d → ZMod p) (c : Fin d → Fin d → ZMod p) (i j : Fin d) (a k : ℕ) :
    (normalizedCocycle (finiteClassTwoCocycle b c)
      (finiteClassTwoBasis i ^ a) (finiteClassTwoBasis j ^ k)).down =
      (if i = j then b i * modPSquareCarry p (a : ZMod p) (k : ZMod p) else 0) +
        (if j < i then -c j i * ((a : ZMod p) * (k : ZMod p)) else 0) := by
  let Q : ℕ+ := ⟨p, (Fact.out : p.Prime).pos⟩
  let : Fact (Nat.Prime (Q : ℕ)) := ⟨(Fact.out : p.Prime)⟩
  have hCarry (x y : ZMod (Q : ℕ)) :
      integralSquareCarry Q x y = modPSquareCarry p x y :=
    integralSquareCarry_prime Q x y
  have h := normalizedCocycle_basis_pow_of_integral_coordinates Q (finiteClassTwoCocycle b c)
    b c (fun v w => by
      simp only [hCarry]
      exact normalizedCocycle_finiteClassTwoCocycle b c v w) i j a k
  rw [hCarry] at h
  exact h

/-- The pth power of the same original standard lift is its prescribed carry coefficient. -/
theorem finiteClassTwoCocycle_basis_power
    (b : Fin d → ZMod p) (c : Fin d → Fin d → ZMod p) (i : Fin d) :
    (⟨0, finiteClassTwoBasis i⟩ : H2CocycleExtension (finiteClassTwoCocycle b c)) ^ p =
      ⟨ULift.up (b i), 1⟩ := by
  let Q : ℕ+ := ⟨p, (Fact.out : p.Prime).pos⟩
  let : Fact (Nat.Prime (Q : ℕ)) := ⟨(Fact.out : p.Prime)⟩
  have hCarry (x y : ZMod (Q : ℕ)) :
      integralSquareCarry Q x y = modPSquareCarry p x y :=
    integralSquareCarry_prime Q x y
  exact cocycle_basis_power_of_integral_coordinates Q (finiteClassTwoCocycle b c) b c
    (fun i j a k => by
      rw [hCarry]
      exact normalizedCocycle_finiteClassTwoCocycle_basis_pow b c i j a k) i

/-- The increasing commutator of the same original standard lifts is its prescribed coefficient. -/
theorem finiteClassTwoCocycle_basis_commutator
    (b : Fin d → ZMod p) (c : Fin d → Fin d → ZMod p) {i j : Fin d} (h : i < j) :
    ⁅(⟨0, finiteClassTwoBasis i⟩ : H2CocycleExtension (finiteClassTwoCocycle b c)),
      (⟨0, finiteClassTwoBasis j⟩ : H2CocycleExtension (finiteClassTwoCocycle b c))⁆ =
        ⟨ULift.up (c i j), 1⟩ := by
  let Q : ℕ+ := ⟨p, (Fact.out : p.Prime).pos⟩
  let : Fact (Nat.Prime (Q : ℕ)) := ⟨(Fact.out : p.Prime)⟩
  have hCarry (x y : ZMod (Q : ℕ)) :
      integralSquareCarry Q x y = modPSquareCarry p x y :=
    integralSquareCarry_prime Q x y
  exact cocycle_basis_commutator_of_integral_coordinates Q (finiteClassTwoCocycle b c) b c
    (fun i j a k => by
      rw [hCarry]
      exact normalizedCocycle_finiteClassTwoCocycle_basis_pow b c i j a k) h

end JannsenWingberg
