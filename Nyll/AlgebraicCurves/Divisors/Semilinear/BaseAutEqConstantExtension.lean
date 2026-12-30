/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Semilinear.UniqueBaseAutEqSmulAlgebraMapEq

/-! # Extending automorphisms of the new constants -/

@[expose] public section

namespace AlgebraicCurve.SemilinearAut

theorem exists_baseAut_eq_of_constantFieldExtension
    (K F K' F' : Type*)
    [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
    [IsAlgClosed K] [CharZero K]
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set
      F)) F)
    (hfg' : ∃ x : F', Transcendental K' x ∧
      FiniteDimensional (IntermediateField.adjoin K' ({x} : Set F')) F')
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤)
    (τ : K' ≃ₐ[K] K') :
    ∃ g : SemilinearAut K' F',
      (∀ a : K', SemilinearAut.baseAut g a = τ a) ∧
      ∀ y : F, g • algebraMap F F' y = algebraMap F F' y := by
  obtain ⟨g, base, action⟩ := (existsUnique_baseAut_eq_smul_algebraMap_eq_of_constantFieldExtension
    K F K' F' hfg hfg' hgen 1 τ.toRingEquiv (fun a => τ.commutes a)).exists
  exact ⟨g, base, fun y => by simpa only [one_smul] using action y⟩

end AlgebraicCurve.SemilinearAut
