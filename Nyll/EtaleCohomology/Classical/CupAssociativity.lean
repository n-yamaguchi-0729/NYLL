/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.RationalAdicCup
import Nyll.EtaleCohomology.Classical.FiniteCupComparison

/-!
# Associativity with explicit total degrees

Allow both intermediate degrees to be specified independently so that
the identity applies directly to a top-degree trace.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory.Abelian
open scoped TensorProduct

namespace EtaleCohomology.Classical

variable (X : Scheme.{u}) (ℓ : ℕ) {a b c ab bc d : ℕ}
    (hab : a + b = ab) (hbc : b + c = bc) (hl : ab + c = d) (hr : a + bc = d)

/-- Associativity of finite cups follows by Yoneda composition. -/
theorem finiteLevelCup_assoc (r : ℕ) (x : finiteLevelCohomology X ℓ r a)
    (y : finiteLevelCohomology X ℓ r b) (z : finiteLevelCohomology X ℓ r c) :
    finiteLevelCup X ℓ r ab c d hl (finiteLevelCup X ℓ r a b ab hab x y) z =
      finiteLevelCup X ℓ r a bc d hr x (finiteLevelCup X ℓ r b c bc hbc y z) := by
  apply (finiteLevelYonedaEquiv X ℓ r d).injective
  simp only [finiteLevelYonedaEquiv_cup]
  exact Ext.comp_assoc _ _ _ hab hbc (by omega)

variable [Fact ℓ.Prime]

/-- Associativity of the integral cup. -/
theorem ellAdicCup_assoc (x : ellAdicCohomology X ℓ a) (y : ellAdicCohomology X ℓ b)
    (z : ellAdicCohomology X ℓ c) :
    ellAdicCup X ℓ ab c d hl (ellAdicCup X ℓ a b ab hab x y) z =
      ellAdicCup X ℓ a bc d hr x (ellAdicCup X ℓ b c bc hbc y z) := by
  apply ellAdicCohomology_ext X ℓ d
  intro r
  exact finiteLevelCup_assoc X ℓ hab hbc hl hr r (x.val r) (y.val r) (z.val r)

/-- Associativity of the rational ℓ-adic cup. -/
theorem rationalEllAdicCup_assoc (x : rationalEllAdicCohomology ℓ X a)
    (y : rationalEllAdicCohomology ℓ X b) (z : rationalEllAdicCohomology ℓ X c) :
    rationalEllAdicCup X ℓ ab c d hl (rationalEllAdicCup X ℓ a b ab hab x y) z =
      rationalEllAdicCup X ℓ a bc d hr x (rationalEllAdicCup X ℓ b c bc hbc y z) := by
  let A := rationalEllAdicCup X ℓ a b ab hab
  let B := rationalEllAdicCup X ℓ b c bc hbc
  let L := rationalEllAdicCup X ℓ ab c d hl
  let R := rationalEllAdicCup X ℓ a bc d hr
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' =>
    exact (((L.flip z).comp (A.flip y)).map_add x x').trans
      ((congrArg₂ (· + ·) hx hx').trans ((R.flip (B y z)).map_add x x').symm)
  | tmul s x =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' =>
      exact (((L.flip z).comp (A (s ⊗ₜ[ℤ_[ℓ]] x))).map_add y y').trans
        ((congrArg₂ (· + ·) hy hy').trans
          (((R (s ⊗ₜ[ℤ_[ℓ]] x)).comp (B.flip z)).map_add y y').symm)
    | tmul t y =>
      induction z using TensorProduct.inductionOn with
      | add z z' hz hz' =>
        exact ((L (A (s ⊗ₜ[ℤ_[ℓ]] x) (t ⊗ₜ[ℤ_[ℓ]] y))).map_add z z').trans
          ((congrArg₂ (· + ·) hz hz').trans
            (((R (s ⊗ₜ[ℤ_[ℓ]] x)).comp (B (t ⊗ₜ[ℤ_[ℓ]] y))).map_add z z').symm)
      | tmul u z =>
        simp only [rationalEllAdicCup_tmul, mul_assoc, ellAdicCup_assoc X ℓ hab hbc hl hr]
        rfl

end EtaleCohomology.Classical
