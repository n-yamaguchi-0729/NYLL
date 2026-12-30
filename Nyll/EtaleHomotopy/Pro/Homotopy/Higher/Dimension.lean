/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Higher.Approximation

/-!
# Dimension bounds for cubical parameters

The cubes and cylinders parametrizing loops and homotopies embed
isometrically in the corresponding real coordinate spaces. Their
Hausdorff dimensions are thus bounded by the expected integers.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped unitInterval

namespace EtaleHomotopy.Higher

private theorem interval_isometry : Isometry (fun t : I ↦ t.val) := fun _ _ ↦ rfl

private theorem cube_isometry (n : ℕ) :
    Isometry (fun z : Fin n → I ↦ fun i ↦ (z i).val) :=
  Isometry.piMap (fun (_ : Fin n) (t : I) ↦ t.val) (fun _ ↦ interval_isometry)

/-- The `n`-cube has Hausdorff dimension at most `n`. -/
theorem dimH_cube (n : ℕ) : dimH (univ : Set (Fin n → I)) ≤ n := by
  rw [← (cube_isometry n).dimH_image]
  exact (dimH_mono (subset_univ _)).trans_eq (Real.dimH_univ_pi_fin n)

/-- The cylinder on the `n`-cube has Hausdorff dimension at most `n + 1`. -/
theorem dimH_cylinder (n : ℕ) : dimH (univ : Set (I × (Fin n → I))) ≤ ↑(n + 1) := by
  rw [← (interval_isometry.prodMap (cube_isometry n)).dimH_image]
  refine (dimH_mono (subset_univ _)).trans_eq ?_
  rw [Real.dimH_univ_eq_finrank, Module.finrank_prod, Module.finrank_self,
    Module.finrank_pi, Fintype.card_fin, Nat.add_comm]

end EtaleHomotopy.Higher
