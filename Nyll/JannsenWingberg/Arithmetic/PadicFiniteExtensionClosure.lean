/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Kummer.Concrete.GaloisClosureTransport
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Separable
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.NumberTheory.Padics.PadicNumbers

/-! # The original finite p-adic extension in one common separable closure -/

public section

namespace JannsenWingberg

universe u

/-- Choose the common-closure embedding once, without changing the original
finite extension algebra. The original absolute Galois group is continuously
identified with the relative group in that same closure, and the identification
is the actual conjugation through the returned field equivalence. -/
theorem exists_padicFiniteExtensionClosure
    (p : ℕ) [Fact p.Prime] (K : Type u) [Field K]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    ∃ j : K →ₐ[ℚ_[p]] SeparableClosure ℚ_[p],
      let _ : Algebra K (SeparableClosure ℚ_[p]) := j.toRingHom.toAlgebra
      let _ : IsScalarTower ℚ_[p] K (SeparableClosure ℚ_[p]) :=
        IsScalarTower.of_algebraMap_eq (fun x => (j.commutes x).symm)
      IsSepClosure K (SeparableClosure ℚ_[p]) ∧
      ∃ (t : SeparableClosure K ≃ₐ[K] SeparableClosure ℚ_[p])
        (e : Gal(SeparableClosure K/K) ≃ₜ* Gal(SeparableClosure ℚ_[p]/K)),
        (∀ x : K, t (algebraMap K (SeparableClosure K) x) = j x) ∧
        ∀ (g : Gal(SeparableClosure K/K)) (x : SeparableClosure K),
          e g (t x) = t (g x) := by
  let j : K →ₐ[ℚ_[p]] SeparableClosure ℚ_[p] := IsSepClosed.lift
  refine ⟨j, ?_⟩
  intro instAlgebra instTower
  have hClosure : IsSepClosure K (SeparableClosure ℚ_[p]) :=
    ⟨inferInstance,
      Algebra.isSeparable_tower_top_of_isSeparable ℚ_[p] K (SeparableClosure ℚ_[p])⟩
  let t : SeparableClosure K ≃ₐ[K] SeparableClosure ℚ_[p] :=
    IsSepClosure.equiv K (SeparableClosure K) (SeparableClosure ℚ_[p])
  refine ⟨hClosure, t, KummerTheory.galoisClosureTransport t, ?_, ?_⟩
  · intro x
    exact t.commutes x
  · intro g x
    rw [KummerTheory.galoisClosureTransport_apply, t.symm_apply_apply]

end JannsenWingberg
