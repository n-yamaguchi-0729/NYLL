/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Nyll.JannsenWingberg.Lifting.FiniteCentralSection
public import Nyll.JannsenWingberg.Lifting.ScalarCentralCoordinates

/-! # Transport for finite central lifting with a scalar kernel -/

public section

noncomputable section

namespace JannsenWingberg

open CategoryTheory ClassFieldTower.Cohomology ClassFieldTower.ProP
open scoped BigOperators commutatorElement IsMulCommutative

variable {p d : ℕ}
variable {E : Type} [Group E]

local notation "V" => Multiplicative (Fin d → ZMod p)

/-- The continuous projection to one coordinate of a cyclic coordinate quotient. -/
def finiteCoordinateCharacter (i : Fin d) : ContinuousH1ZMod (p := p) (G := V) :=
  { toFun := fun x => (show Fin d → ZMod p from x) i
    map_zero' := rfl
    map_add' := fun _ _ => rfl
    continuous_toFun := continuous_of_discreteTopology }

/-- Evaluating a coordinate character gives the corresponding component. -/
theorem finiteCoordinateCharacter_apply (i : Fin d) (v : Additive V) :
    finiteCoordinateCharacter (p := p) i v = (show Fin d → ZMod p from v) i := by
  change (show Fin d → ZMod p from v) i = _
  rfl

section PrimeCarries

variable [Fact p.Prime]

/-- The carry is the quotient of the sum of the standard residues by `p`. -/
theorem modPSquareCarry_value (a b : ZMod p) :
    modPSquareCarry p a b = (((a.val + b.val) / p : ℕ) : ZMod p) := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  apply modPSquareInclusion_injective p
  rw [modPSquareInclusion_carry, modPSquareInclusion_natCast, ← Nat.cast_add, ZMod.val_add]
  have h := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) (Nat.mod_add_div (a.val + b.val) p)
  rw [Nat.cast_add] at h
  symm
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h)

/-- The factor of the ordered section in a scalar central extension is the weighted sum of
coordinate carries and reversed coordinate products. -/
theorem finiteCentralSection_mul_scalar
    (ι : Multiplicative (ZMod p) →* E) (hCentral : ι.range ≤ Subgroup.center E)
    (y : Fin d → E) (b : Fin d → ZMod p) (c : Fin d → Fin d → ZMod p)
    (hb : ∀ i, ι (Multiplicative.ofAdd (b i)) = y i ^ p)
    (hc : ∀ j i, ι (Multiplicative.ofAdd (c j i)) = ⁅y j, y i⁆)
    (v w : Fin d → ZMod p) :
    finiteCentralSection y v * finiteCentralSection y w = ι (Multiplicative.ofAdd
      ((∑ i, b i * modPSquareCarry p (v i) (w i)) +
        ∑ k : Fin d × Fin d, (if k.1 < k.2 then c k.2 k.1 else 0) * (v k.2 * w k.1))) *
          finiteCentralSection y (v + w) := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let j := ι.codRestrict (Subgroup.center E) (fun a => hCentral ⟨a, rfl⟩)
  let m (i : Fin d) := j (Multiplicative.ofAdd (b i))
  let k (j₀ i : Fin d) := j (Multiplicative.ofAdd (c j₀ i))
  have hP : ∀ i, (m i).val = y i ^ p := hb
  have hC : ∀ j₀ i, (k j₀ i).val = ⁅y j₀, y i⁆ := hc
  rw [finiteCentralSection_mul y m k hP hC]
  have hPower : (∏ i, m i ^ (((v i).val + (w i).val) / p)) =
      j (Multiplicative.ofAdd (∑ i, b i * modPSquareCarry p (v i) (w i))) := by
    rw [ofAdd_sum, map_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [modPSquareCarry_value, mul_comm (b i), ← nsmul_eq_mul, ofAdd_nsmul, map_pow]
  have hComm : (∏ i, ∏ j₀, if i < j₀ then k j₀ i ^ ((v j₀).val * (w i).val) else 1) =
      j (Multiplicative.ofAdd
        (∑ a : Fin d × Fin d, (if a.1 < a.2 then c a.2 a.1 else 0) * (v a.2 * w a.1))) := by
    rw [Fintype.sum_prod_type, ofAdd_sum, map_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [ofAdd_sum, map_prod]
    refine Finset.prod_congr rfl (fun j₀ _ => ?_)
    by_cases hij : i < j₀
    · have he : (((v j₀).val * (w i).val : ℕ) : ZMod p) = v j₀ * w i := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [ite_eq_left hij, ite_eq_left hij, ← he, mul_comm (c j₀ i), ← nsmul_eq_mul,
        ofAdd_nsmul, map_pow]
    · rw [ite_eq_right hij, ite_eq_right hij, zero_mul, ofAdd_zero, map_one]
  rw [hPower, hComm, ← map_mul, ← ofAdd_add, add_comm]
  rfl

end PrimeCarries

attribute [local instance] ClassFieldTower.ProP.continuousH1ZModModule

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [TopologicalSpace E] [DiscreteTopology E]

section PrimeTransport

variable [Fact p.Prime]

/-- The cup and Bockstein comparison transports lifts through any scalar central extension
of the given finite coordinate quotient. The section and its factors come from basis lifts. -/
theorem exists_lift_of_coordinate_cup_bockstein
    (q : E →ₜ* V) (hq : Function.Surjective q) (r : G →ₜ* V) (r' : H →ₜ* V)
    (ι : Multiplicative (ZMod p) →* E) (hι : Function.Injective ι)
    (hRange : ι.range = q.toMonoidHom.ker) (hCentral : ι.range ≤ Subgroup.center E)
    (compare : continuousCohomologyZModPLifted p G 2 →+ continuousCohomologyZModPLifted p H 2)
    (hBockstein : ∀ i,
      compare (modPBockstein p
        (continuousH1ZModRestriction (p := p) r (finiteCoordinateCharacter i))) =
        modPBockstein p (continuousH1ZModRestriction (p := p) r' (finiteCoordinateCharacter i)))
    (hCup : ∀ i j, compare (continuousH1CupClassLifted
      (continuousH1ZModRestriction (p := p) r (finiteCoordinateCharacter i))
      (continuousH1ZModRestriction (p := p) r (finiteCoordinateCharacter j))) =
        continuousH1CupClassLifted
          (continuousH1ZModRestriction (p := p) r' (finiteCoordinateCharacter i))
          (continuousH1ZModRestriction (p := p) r' (finiteCoordinateCharacter j)))
    (hLift : ∃ f : G →ₜ* E, q.comp f = r) :
    ∃ f' : H →ₜ* E, q.comp f' = r' := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  choose y hy using fun i : Fin d => hq (Multiplicative.ofAdd (Pi.single i 1))
  have hPow (i : Fin d) : y i ^ p ∈ ι.range := by
    rw [hRange]
    apply MonoidHom.mem_ker.mpr
    change q (y i ^ p) = 1
    rw [map_pow, hy]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd, toAdd_one]
    funext j
    change p • ((Pi.single i (1 : ZMod p) : Fin d → ZMod p) j) = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hComm (j i : Fin d) : ⁅y j, y i⁆ ∈ ι.range := by
    rw [hRange]
    apply MonoidHom.mem_ker.mpr
    change q ⁅y j, y i⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _
  choose b hb using hPow
  choose c hc using hComm
  let s (v : V) := finiteCentralSection y (show Fin d → ZMod p from v)
  have hs (v : V) : q (s v) = v :=
    map_finiteCentralSection q.toMonoidHom y hy (show Fin d → ZMod p from v)
  let n (k : Fin d × Fin d) : ZMod p := if k.1 < k.2 then (c k.2 k.1).toAdd else 0
  exact exists_lift_of_preserves_cup_bockstein_coordinates q r r' ι hι hRange hCentral s hs
    finiteCoordinateCharacter (fun k => finiteCoordinateCharacter k.2)
    (fun k => finiteCoordinateCharacter k.1) (fun i => (b i).toAdd) n
    (fun v w => finiteCentralSection_mul_scalar ι hCentral y
      (fun i => (b i).toAdd) (fun j i => (c j i).toAdd)
      (fun i => by rw [ofAdd_toAdd]; exact hb i)
      (fun j i => by rw [ofAdd_toAdd]; exact hc j i) v w)
    compare hBockstein (fun k => hCup k.2 k.1) hLift

end PrimeTransport

omit [TopologicalSpace E] [DiscreteTopology E] in
/-- Ordered lifts in a scalar central extension at every positive exponent
have precisely the integral carries and reversed commutator products as factors. -/
theorem finiteCentralSection_mul_integral_scalar
    (Q : ℕ+) (ι : Multiplicative (ZMod (Q : ℕ)) →* E)
    (hCentral : ι.range ≤ Subgroup.center E)
    (y : Fin d → E) (b : Fin d → ZMod (Q : ℕ))
    (c : Fin d → Fin d → ZMod (Q : ℕ))
    (hb : ∀ i, ι (Multiplicative.ofAdd (b i)) = y i ^ (Q : ℕ))
    (hc : ∀ j i, ι (Multiplicative.ofAdd (c j i)) = ⁅y j, y i⁆)
    (v w : Fin d → ZMod (Q : ℕ)) :
    finiteCentralSection y v * finiteCentralSection y w = ι (Multiplicative.ofAdd
      ((∑ i, b i * integralSquareCarry Q (v i) (w i)) +
        ∑ k : Fin d × Fin d, (if k.1 < k.2 then c k.2 k.1 else 0) * (v k.2 * w k.1))) *
          finiteCentralSection y (v + w) := by
  let : NeZero (Q : ℕ) := ⟨Q.pos.ne'⟩
  let j := ι.codRestrict (Subgroup.center E) (fun a => hCentral ⟨a, rfl⟩)
  let m (i : Fin d) := j (Multiplicative.ofAdd (b i))
  let k (j₀ i : Fin d) := j (Multiplicative.ofAdd (c j₀ i))
  have hP : ∀ i, (m i).val = y i ^ (Q : ℕ) := hb
  have hC : ∀ j₀ i, (k j₀ i).val = ⁅y j₀, y i⁆ := hc
  rw [finiteCentralSection_mul y m k hP hC]
  have hPower : (∏ i, m i ^ (((v i).val + (w i).val) / (Q : ℕ))) =
      j (Multiplicative.ofAdd (∑ i, b i * integralSquareCarry Q (v i) (w i))) := by
    rw [ofAdd_sum, map_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [integralSquareCarry, mul_comm (b i), ← nsmul_eq_mul, ofAdd_nsmul, map_pow]
  have hComm : (∏ i, ∏ j₀, if i < j₀ then k j₀ i ^ ((v j₀).val * (w i).val) else 1) =
      j (Multiplicative.ofAdd
        (∑ a : Fin d × Fin d, (if a.1 < a.2 then c a.2 a.1 else 0) * (v a.2 * w a.1))) := by
    rw [Fintype.sum_prod_type, ofAdd_sum, map_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [ofAdd_sum, map_prod]
    refine Finset.prod_congr rfl (fun j₀ _ => ?_)
    by_cases hij : i < j₀
    · have he : (((v j₀).val * (w i).val : ℕ) : ZMod (Q : ℕ)) = v j₀ * w i := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [ite_eq_left hij, ite_eq_left hij, ← he, mul_comm (c j₀ i), ← nsmul_eq_mul,
        ofAdd_nsmul, map_pow]
    · rw [ite_eq_right hij, ite_eq_right hij, zero_mul, ofAdd_zero, map_one]
  rw [hPower, hComm, ← map_mul, ← ofAdd_add, add_comm]
  rfl

/-- At Q = p^s as well as any positive exponent, the actual integral cup and
Bockstein comparison lifts the same prescribed map through a scalar central
extension. The factor set is constructed from lifts of its coordinate basis. -/
theorem exists_lift_of_coordinate_integral_cup_bockstein
    (Q : ℕ+)
    (q : E →ₜ* Multiplicative (Fin d → ZMod (Q : ℕ))) (hq : Function.Surjective q)
    (r : G →ₜ* Multiplicative (Fin d → ZMod (Q : ℕ)))
    (r' : H →ₜ* Multiplicative (Fin d → ZMod (Q : ℕ)))
    (ι : Multiplicative (ZMod (Q : ℕ)) →* E) (hι : Function.Injective ι)
    (hRange : ι.range = q.toMonoidHom.ker) (hCentral : ι.range ≤ Subgroup.center E)
    (compare : continuousCohomologyZModPLifted (Q : ℕ) G 2 →+
      continuousCohomologyZModPLifted (Q : ℕ) H 2)
    (hBockstein : ∀ i,
      compare (integralBockstein Q
        (continuousH1ZModRestriction (p := (Q : ℕ)) r (finiteCoordinateCharacter i))) =
        integralBockstein Q
          (continuousH1ZModRestriction (p := (Q : ℕ)) r' (finiteCoordinateCharacter i)))
    (hCup : ∀ i j, compare (continuousH1CupClassLifted
      (continuousH1ZModRestriction (p := (Q : ℕ)) r (finiteCoordinateCharacter i))
      (continuousH1ZModRestriction (p := (Q : ℕ)) r (finiteCoordinateCharacter j))) =
        continuousH1CupClassLifted
          (continuousH1ZModRestriction (p := (Q : ℕ)) r' (finiteCoordinateCharacter i))
          (continuousH1ZModRestriction (p := (Q : ℕ)) r' (finiteCoordinateCharacter j)))
    (hLift : ∃ f : G →ₜ* E, q.comp f = r) :
    ∃ f' : H →ₜ* E, q.comp f' = r' := by
  let : NeZero (Q : ℕ) := ⟨Q.pos.ne'⟩
  choose y hy using fun i : Fin d => hq (Multiplicative.ofAdd (Pi.single i 1))
  have hPow (i : Fin d) : y i ^ (Q : ℕ) ∈ ι.range := by
    rw [hRange]
    apply MonoidHom.mem_ker.mpr
    change q (y i ^ (Q : ℕ)) = 1
    rw [map_pow, hy]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd, toAdd_one]
    funext j
    change (Q : ℕ) • ((Pi.single i (1 : ZMod (Q : ℕ)) : Fin d → ZMod (Q : ℕ)) j) = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hComm (j i : Fin d) : ⁅y j, y i⁆ ∈ ι.range := by
    rw [hRange]
    apply MonoidHom.mem_ker.mpr
    change q ⁅y j, y i⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _
  choose b hb using hPow
  choose c hc using hComm
  let s (v : Multiplicative (Fin d → ZMod (Q : ℕ))) :=
    finiteCentralSection y (show Fin d → ZMod (Q : ℕ) from v)
  have hs (v : Multiplicative (Fin d → ZMod (Q : ℕ))) : q (s v) = v :=
    map_finiteCentralSection q.toMonoidHom y hy (show Fin d → ZMod (Q : ℕ) from v)
  let n (k : Fin d × Fin d) : ZMod (Q : ℕ) := if k.1 < k.2 then (c k.2 k.1).toAdd else 0
  exact exists_lift_of_preserves_integral_cup_bockstein_coordinates Q q r r' ι hι hRange hCentral
    s hs finiteCoordinateCharacter (fun k => finiteCoordinateCharacter k.2)
    (fun k => finiteCoordinateCharacter k.1) (fun i => (b i).toAdd) n
    (fun v w => finiteCentralSection_mul_integral_scalar Q ι hCentral y
      (fun i => (b i).toAdd) (fun j i => (c j i).toAdd)
      (fun i => by rw [ofAdd_toAdd]; exact hb i)
      (fun j i => by rw [ofAdd_toAdd]; exact hc j i) v w)
    compare hBockstein (fun k => hCup k.2 k.1) hLift

end JannsenWingberg
