/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.Comparison
public import Nyll.EtaleHomotopy.Pro.Cohomology.IntegralComparison

/-!
# Simplicial and singular cohomology agree

The unit of the realization–singular adjunction induces an isomorphism
on cohomology with arbitrary abelian coefficients. Consequently ordinary
simplicial cohomology and its continuous pro-extension both factor
through their respective homotopy categories.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe w t u

namespace EtaleHomotopy

variable (M : AddCommGrpCat.{u}) (n : ℕ)

/-- Realization comparison is a natural isomorphism in every degree. -/
instance isIso_realizationCohomologyComparison :
    IsIso (realizationCohomologyComparison.{u} M n) := by
  have (X : SSet.{u}ᵒᵖ) : IsIso ((realizationCohomologyComparison M n).app X) :=
    isIso_simplicialCohomology_map_of_integral M n (sSetTopAdj.unit.app X.unop)
      (integralComparison X.unop)
  exact NatIso.isIso_of_isIso_app _

/-- Ordinary simplicial cohomology inverts weak equivalences. -/
theorem simplicialCohomology_inverts :
    simplicialWeakEquivalences.{u}.op.IsInvertedBy (simplicialCohomology M n) :=
  (MorphismProperty.IsInvertedBy.iff_of_iso _
    (asIso (realizationCohomologyComparison M n))).mp (realizationCohomology_inverts M n)

/-- The cohomology functor on the homotopy category computes simplicial cohomology. -/
def simplicialCohomologyIso :
    simplicialHomotopyType.{u}.op ⋙ homotopyCohomology M n ≅ simplicialCohomology M n :=
  homotopyCohomologyIso M n ≪≫ asIso (realizationCohomologyComparison M n)

namespace ProSSet

/-- Stagewise comparison induces an isomorphism on continuous cohomology. -/
instance isIso_continuousCohomologyComparison :
    IsIso (continuousCohomologyComparison.{w, t} M n) :=
  inferInstanceAs (IsIso ((Pro.extendFunctor.{w, t} _ _).map
    (Functor.whiskerRight (realizationCohomologyComparison M n)
      AddCommGrpCat.uliftFunctor.{max w t})))

/-- Continuous simplicial cohomology factors through the pro-homotopy type. -/
def continuousCohomologyIso :
    toProHoSSet.{w, t, u}.op ⋙ ProHoSSet.cohomology M n ≅ continuousCohomology M n :=
  continuousRealizationCohomologyIso M n ≪≫ asIso (continuousCohomologyComparison M n)

/-- An isomorphism on pro-homotopy types induces an isomorphism on continuous
simplicial cohomology. -/
theorem isIso_continuousCohomology_map {X Y : Pro.{w, t} SSet.{u}}
    (f : X ⟶ Y) [IsIso (toProHoSSet.map f)] :
    IsIso ((continuousCohomology M n).map f.op) := by
  let e := continuousCohomologyIso.{w, t} M n
  rw [← NatIso.naturality_2 e.symm f.op, Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op]
  infer_instance

end ProSSet

end EtaleHomotopy
