/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.Separation
public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.SingularColimit

/-!
# Integral realization comparison for simplicial sets

Take the filtered colimit of the comparison on the finite stages of
the skeletal filtration. Realization preserves all colimits, and the
realized stages are T₁ spaces joined by closed embeddings, so singular
simplices preserve this particular colimit as well.
-/

@[expose] public section

open CategoryTheory Limits SSet Topology
open scoped Simplicial

universe u

namespace EtaleHomotopy

open Cell

/-- The unit of the realization–singular adjunction induces a quasi-isomorphism
on integral chains of every simplicial set. -/
theorem integralComparison (X : SSet.{u}) : IntegralComparison X := by
  have : ∀ n, T1Space (((filtration X) ⋙ SSet.toTop).obj n) := stage_t1 X
  refine IntegralComparison.of_colimit (relativeCellComplex X).isColimit ?_
    (fun n ↦ IntegralComparison.stage_comparison n X)
  exact Sequential.singularIsColimit
    (isColimitOfPreserves SSet.toTop (relativeCellComplex X).isColimit) (step_closed X)

end EtaleHomotopy
