/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.ExactColimit
public import Nyll.EtaleHomotopy.Pro.Cohomology.Excision.Attachment

/-!
# Realization comparison and exact colimits

For a colimit preserved by the realization followed by the singular
simplicial set functor, exactness of the corresponding colimit of abelian
groups transfers the integral comparison theorem to the colimit.
-/

@[expose] public section

open CategoryTheory Limits

universe w t u

namespace EtaleHomotopy.IntegralComparison

open Excision

variable {J : Type t} [Category.{w} J] [HasColimitsOfShape J (Type u)]
  [HasColimitsOfShape J AddCommGrpCat.{u}] [HasExactColimitsOfShape J AddCommGrpCat.{u}]
  {F : J ⥤ SSet.{u}} {c : Cocone F}

/-- The integral comparison passes to an exact colimit if the singular
simplicial set of the realization preserves that colimit. -/
theorem of_colimit (hc : IsColimit c)
    (h' : IsColimit ((SSet.toTop ⋙ TopCat.toSSet).mapCocone c))
    (h : ∀ j, IntegralComparison (F.obj j)) : IntegralComparison c.pt := by
  have : PreservesColimitsOfShape J integralChains.{u} := chains_preserve_colimits J _
  let φ : F ⟶ F ⋙ SSet.toTop ⋙ TopCat.toSSet := Functor.whiskerLeft F sSetTopAdj.unit
  refine Cell.quasiIso_colimit (Functor.whiskerRight φ integralChains)
    (fun j ↦ h j) (isColimitOfPreserves integralChains hc) (isColimitOfPreserves integralChains h')
    (integralChains.map (sSetTopAdj.unit.app c.pt)) ?_
  intro j
  change integralChains.map (c.ι.app j) ≫ integralChains.map (sSetTopAdj.unit.app c.pt) =
    integralChains.map (sSetTopAdj.unit.app (F.obj j)) ≫
      integralChains.map ((SSet.toTop ⋙ TopCat.toSSet).map (c.ι.app j))
  rw [← integralChains.map_comp, ← integralChains.map_comp]
  exact integralChains.congr_map (sSetTopAdj.unit.naturality _)

end EtaleHomotopy.IntegralComparison
