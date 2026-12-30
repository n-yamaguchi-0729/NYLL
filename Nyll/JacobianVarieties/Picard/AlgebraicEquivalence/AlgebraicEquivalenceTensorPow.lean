/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroGroupCut
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal

/-! # Tensor powers in the algebraically trivial subgroup -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.RelPicard

namespace AlgebraicGeometry.RelPicard

/-- Algebraic triviality is preserved by all nonnegative tensor powers. -/
theorem IsAlgEquivZero.tensorPow
    {k : Type u} [Field k] {A : Scheme.{u}} {a : A ⟶ Spec (CommRingCat.of k)} {L : A.Modules}
    (hL : IsAlgEquivZero a L) (n : ℕ) : IsAlgEquivZero a (L.tensorPow n) := by
  refine Nat.rec (motive := fun i => IsAlgEquivZero a (L.tensorPow i)) ?_
    (fun _ ih => ih.tensor hL) n
  exact IsAlgEquivZero.of_trivial a (Iso.refl _)

end AlgebraicGeometry.RelPicard
