/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIICurveBoundAffineLine
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIAssembly
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIWeightBound
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LaumonFlatLevelZeroFirstProjectionProof

/-!
# The curve estimate for the parameter space of a pencil

For the quotient by the geometrically constant part one has pointwise
weights and realizability. The open affine line estimate uses these
directly, without the construction of a compatible system for the quotient.
-/

public section

universe u

open Stacks.EtaleCohomology

namespace EtaleCohomology

/-- The compact support weight bound on an affine open of the line.
The fibre purity and degeneration inputs are both discharged. -/
theorem weilIICurveBoundOpenAffineLine : WeilIICurveBoundOpenAffineLine.{u} :=
  weilIICurveBoundOpenAffineLine_of_laumonInputs
    (laumonFibrePurityInput_of_absIrr' laumonFourierLineAbsIrrInput'
      laumonFourierLineLatticeInput)
    (laumonDegenerationFamilyInput_of_noPunctualSections
      (laumonFamilyNoPunctualSectionsInput'_of_levelZero'
        (laumonFamilyFlatLevelZeroVanishingInput'_of_firstProjection
          laumonFamilyFirstProjectionVanishingInput')))

end EtaleCohomology
