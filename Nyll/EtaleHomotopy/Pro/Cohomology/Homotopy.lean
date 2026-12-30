/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Continuous
public import Nyll.EtaleHomotopy.Pro.Cohomology.Realization
public import Nyll.EtaleHomotopy.Pro.Homotopy.Pro
public import Nyll.EtaleHomotopy.Pro.Extension.Pullback

/-!
# Continuous cohomology on the pro-homotopy category

The filtered colimit of the singular cohomology groups of the realizations
factors through the pro-category of homotopy types. We also record the
natural comparison with continuous simplicial cohomology.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe w t u

namespace EtaleHomotopy

variable (M : AddCommGrpCat.{u}) (n : ℕ)

/-- Continuous cohomology of a pro-object of the homotopy category. -/
noncomputable def ProHoSSet.cohomology :
    (Pro.{w, t} HoSSet.{u})ᵒᵖ ⥤ AddCommGrpCat.{max w t u} :=
  Pro.extend (homotopyCohomology M n ⋙ AddCommGrpCat.uliftFunctor.{max w t})

namespace ProSSet

/-- Continuous cohomology obtained from singular cochains on realizations. -/
noncomputable def continuousRealizationCohomology :
    (Pro.{w, t} SSet.{u})ᵒᵖ ⥤ AddCommGrpCat.{max w t u} :=
  Pro.extend (realizationCohomology M n ⋙ AddCommGrpCat.uliftFunctor.{max w t})

/-- The realization construction factors through the pro-homotopy type. -/
noncomputable def continuousRealizationCohomologyIso :
    toProHoSSet.{w, t, u}.op ⋙ ProHoSSet.cohomology M n ≅
      continuousRealizationCohomology M n := by
  let H := homotopyCohomology.{u} M n ⋙ AddCommGrpCat.uliftFunctor.{max w t}
  change (Pro.map simplicialHomotopyType).op ⋙ Pro.extend H ≅ _
  rw [← Pro.extend_comp]
  exact (Pro.extendFunctor _ _).mapIso
    (Functor.isoWhiskerRight (homotopyCohomologyIso M n) AddCommGrpCat.uliftFunctor)

/-- Comparison of continuous realization cohomology with cohomology of
the simplicial cochain complexes, induced by the unit at every stage. -/
noncomputable def continuousCohomologyComparison :
    continuousRealizationCohomology.{w, t} M n ⟶ continuousCohomology M n :=
  Pro.extendNatTrans
    (Functor.whiskerRight (realizationCohomologyComparison M n)
      AddCommGrpCat.uliftFunctor.{max w t})

/-- Any morphism inducing an isomorphism of pro-homotopy types induces
an isomorphism on continuous realization cohomology. -/
theorem isIso_continuousRealizationCohomology_map {X Y : Pro.{w, t} SSet.{u}}
    (f : X ⟶ Y) [IsIso (toProHoSSet.map f)] :
    IsIso ((continuousRealizationCohomology M n).map f.op) := by
  let e := continuousRealizationCohomologyIso.{w, t} M n
  rw [← NatIso.naturality_2 e.symm f.op, Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op]
  infer_instance

end ProSSet

end EtaleHomotopy
