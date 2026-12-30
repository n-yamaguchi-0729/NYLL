/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Higher.Compression
public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.Separation

/-!
# Deformation into the skeletal filtration

Relative cellular approximation in the case of a fixed target
skeleton and a compact metric parameter of smaller Hausdorff dimension.
The inclusion of all cells through dimension `n + 1` therefore induces
a bijection on the `n`th homotopy group at every point of that stage.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Topology SSet MeasureTheory
open scoped Simplicial unitInterval

universe u

namespace EtaleHomotopy.Higher

open Cell

variable (X : SSet.{u}) {K : Type} [MetricSpace K] [CompactSpace K]

/-- Inclusion of the simplices generated below dimension `m`. -/
abbrev stageIn (m : ℕ) : stage X m ⟶ X := (skeletonOfMono (emptyIn X) m).ι

/-- Every step permits relative compression for lower dimensional parameters. -/
theorem compress_step (m : ℕ) (h : dimH (Set.univ : Set K) < m) :
    Compresses K (SSet.toTop.map (step X m)) :=
  deform_attachment ((relativeCellComplexOfMono.isPushout (emptyIn X) m).flip.map SSet.toTop)
    (attachingDeformation X m)
    (copiesCenters (relativeCellComplexOfMono.Cell (emptyIn X) m) (∂Δ[m]).ι
      (neighborhoodDeformation m) (simplexCenters m)) h

/-- Relative cellular approximation for a compact metric parameter space. -/
theorem compress_stage (m : ℕ) (h : dimH (Set.univ : Set K) < m) :
    Compresses K (SSet.toTop.map (stageIn X m)) := by
  have : ∀ j, T1Space (((filtration X) ⋙ SSet.toTop).obj j) := stage_t1 X
  exact compress_sequential (isColimitOfPreserves SSet.toTop (relativeCellComplex X).isColimit)
    (step_closed X) (n := m) (fun j hj ↦ compress_step X j (h.trans_le (by exact_mod_cast hj)))

/-- Every skeletal inclusion is a closed embedding under realization. -/
theorem stageIn_closed (m : ℕ) : IsClosedEmbedding (SSet.toTop.map (stageIn X m)) :=
  Sequential.ι_closed (isColimitOfPreserves SSet.toTop (relativeCellComplex X).isColimit)
    (step_closed X) m

/-- Homotopy groups in degree `n` stabilize once all `(n+1)`-cells are present. -/
theorem bijective_map_stageIn {n : ℕ} [NeZero n] {m : ℕ} (h : n + 1 < m)
    (x : |stage X m|) :
    Function.Bijective (map (Fin n) (SSet.toTop.map (stageIn X m)).hom (x := x) rfl) := by
  have hi := (stageIn_closed X m).injective
  exact ⟨injective_map_of_cylinder hi
    (compress_stage X m ((dimH_cylinder n).trans_lt (by exact_mod_cast h))) x,
    surjective_map_of_cube hi
      (compress_stage X m ((dimH_cube n).trans_lt (by exact_mod_cast Nat.lt_of_succ_lt h))) x⟩

end EtaleHomotopy.Higher
