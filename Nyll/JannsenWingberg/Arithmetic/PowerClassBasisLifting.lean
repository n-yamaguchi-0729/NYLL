/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PowerClassReduction
public import Nyll.JannsenWingberg.Arithmetic.PrincipalUnitPowerClassRepresentation
public import Nyll.JannsenWingberg.FiniteAlgebra.PrimePowerBasisLifting
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Lifting a basis in the original field power classes -/

public section

open ClassFieldTheory Module ProCGroups.FiniteAlgebra

namespace JannsenWingberg.Arithmetic

/-- The actual reduction of field power classes supplies the kernel required
to lift a given mod-p basis. Every lifted basis vector still has that same
specified reduced class. -/
theorem exists_primePowerPowerClassEquiv_lifting_basis
    (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] (s : ℕ) (hs : 0 < s) (d : ℕ)
    (hCard : Nat.card (Kˣ ⧸ (powMonoidHom (p ^ s) : Kˣ →* Kˣ).range) = (p ^ s) ^ d) :
    let m : ℕ+ := ⟨p, (Fact.out : p.Prime).pos⟩
    let _ : Module (ZMod p) (Additive (PowerClassGroup K m)) := powerClassZModModule K m
    ∀ b : Basis (Fin d) (ZMod p) (Additive (PowerClassGroup K m)),
      let n : ℕ+ := ⟨p ^ s, pow_pos (Fact.out : p.Prime).pos s⟩
      let _ : Module (ZMod (p ^ s)) (Additive (PowerClassGroup K n)) :=
        powerClassZModModule K n
      ∃ e : (Fin d → ZMod (p ^ s)) ≃ₗ[ZMod (p ^ s)] Additive (PowerClassGroup K n),
        ∀ i : Fin d,
          (powerClassReduction K m n (dvd_pow_self p hs.ne')).toAdditive
            (e (Pi.single i 1)) = b i := by
  intro m instModp b n instModq
  let M := Additive (PowerClassGroup K n)
  let V := Additive (PowerClassGroup K m)
  let hd : (m : ℕ) ∣ (n : ℕ) := dvd_pow_self p hs.ne'
  let r : M →+ V := (powerClassReduction K m n hd).toAdditive
  have hr : Function.Surjective r := by
    intro x
    obtain ⟨y, hy⟩ := powerClassReduction_surjective K m n hd x.toMul
    exact ⟨Additive.ofMul y, congrArg Additive.ofMul hy⟩
  have hKer (x : M) (hx : r x = 0) : ∃ y : M, p • y = x := by
    have hx' : powerClassReduction K m n hd x.toMul = 1 :=
      congrArg Additive.toMul hx
    obtain ⟨y, hy⟩ := (powerClassReduction_eq_one_iff K m n hd x.toMul).mp hx'
    refine ⟨Additive.ofMul y, ?_⟩
    exact congrArg Additive.ofMul hy
  have hSize : Nat.card M = (p ^ s) ^ d :=
    (Nat.card_congr (Additive.toMul : M ≃ PowerClassGroup K n)).trans hCard
  exact exists_primePowerLinearEquiv_lifting_basis p s d M V r hr hKer b hSize

end JannsenWingberg.Arithmetic
