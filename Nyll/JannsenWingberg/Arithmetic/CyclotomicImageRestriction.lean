/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.LocalField.Padic.PrimitiveRootTeichmullerCharacter
public import Mathlib.Algebra.Group.Subgroup.Map

/-! # Finite cyclotomic images under the actual restriction of scalars -/

public section

namespace JannsenWingberg.CyclotomicMarking

universe u v w

/-- In the same ambient field and on the same primitive root, scalar
restriction preserves the image of any subgroup under the cyclotomic action. -/
theorem map_autToPow_restrictScalars
    (F : Type u) (K : Type v) (L : Type w)
    [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    (H : Subgroup (L ≃ₐ[K] L)) {n : ℕ} [NeZero n]
    {ζ : L} (hζ : IsPrimitiveRoot ζ n) :
    (H.map (AlgEquiv.restrictScalarsHom F)).map (hζ.autToPow F) =
      H.map (hζ.autToPow K) := by
  rw [Subgroup.map_map]
  congr 1

end JannsenWingberg.CyclotomicMarking
