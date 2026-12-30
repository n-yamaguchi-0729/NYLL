/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.Sections
public import Nyll.EtaleCohomology.Sites.ConstantPullback
import Nyll.EtaleCohomology.Sites.ConstantPullbackCompositionAcrossSites
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.LimitCohomologyRestriction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.RestrictionSectionsCorepresentation

/-!
# Compatibility of the two inverse images of a constant sheaf

NYLL uses a chosen terminal object of the small étale site. The
cohomological edge construction uses the identity étale scheme.
Both comparisons have the same adjoint after transport along the
unique isomorphism between terminal objects.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology Opposite
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The inverse image comparison on a constant abelian sheaf agrees with
the one defined using the chosen terminal object. -/
theorem constantComparison (M : Ab.{u + 1}) :
    (Sites.constantSheafCompLeftAdjointIso (smallEtaleBaseChange f) Ab.{u + 1}
      terminalIsTerminal (terminalIsTerminal.isTerminalObj (smallEtaleBaseChange f) (⊤_ Y.Etale))
      (smallEtalePullbackAb f) (smallEtaleAdjunctionAb f)).hom.app M =
    (smallEtalePullbackAbConstantIso f).hom.app M := by
  have : MorphismProperty.ContainsIdentities (@Etale : MorphismProperty Scheme.{u}) :=
    ⟨fun _ => inferInstance⟩
  let hY : IsTerminal (Scheme.Etale.mk (𝟙 Y)) := MorphismProperty.Over.mkIdTerminal _ _
  let hX : IsTerminal (Scheme.Etale.mk (𝟙 X)) := MorphismProperty.Over.mkIdTerminal _ _
  let hF := smallEtaleBaseChangeFinalIsTerminal f
  refine LimitSiteBridge.eq_leftAdjointCompIso_hom_app (smallEtaleConstantAdj Y)
    (smallEtaleAdjunctionAb f) (smallEtaleConstantAdj X) (smallEtalePushforwardAbΓIso f) M _ ?_
  have h := Sites.constantSheafCompLeftAdjointIso_unit_betweenSites Y.smallEtaleTopology
    X.smallEtaleTopology Ab.{u + 1} (smallEtaleBaseChange f) terminalIsTerminal
    (terminalIsTerminal.isTerminalObj (smallEtaleBaseChange f) (⊤_ Y.Etale)) hY hF
    (smallEtalePullbackAb f) (smallEtaleAdjunctionAb f) M
  rw [← Category.assoc, smallEtalePushforwardAbΓIso_hom_app]
  refine Eq.trans ?_ (congrArg (· ≫ _) h.symm)
  exact (constantSheafAdj_unit_app_comp_map X.smallEtaleTopology Ab.{u + 1} hF hX
    (hF.from _) M).symm

end EtaleCohomology.Families
