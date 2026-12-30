/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Covering.Attachment
public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.ExactColimit

/-!
# Colimits in the comparison over coverings

Lift both diagrams to the slice over the target of the map of colimits,
then apply base change and integral chains. These functors both preserve
the colimit. Exactness of the colimit in abelian groups now gives the
result for the map between the unions.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe u w v

namespace EtaleHomotopy.CartesianCover

open Excision

variable {J : Type w} [Category.{v} J] {F G : J ⥤ SSet.{u}}
  {c : Cocone F} {d : Cocone G}

private def sliceTransformation (φ : F ⟶ G) (f : c.pt ⟶ d.pt)
    (h : ∀ j, c.ι.app j ≫ f = φ.app j ≫ d.ι.app j) :
    Over.lift F (c.ι ≫ (Functor.const J).map (f ≫ 𝟙 d.pt)) ⟶
      Over.lift G (d.ι ≫ (Functor.const J).map (𝟙 d.pt)) where
  app j := overMap (φ.app j) _ _ (by
    change φ.app j ≫ d.ι.app j ≫ 𝟙 d.pt = c.ι.app j ≫ f ≫ 𝟙 d.pt
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ 𝟙 d.pt) (h j).symm).trans (Category.assoc _ _ _)))
  naturality _ _ a := Over.OverMorphism.ext (φ.naturality a)

variable [HasColimitsOfShape J (Type u)] [HasColimitsOfShape J AddCommGrpCat.{u}]
  [HasExactColimitsOfShape J AddCommGrpCat.{u}]

/-- The comparison over all coverings is closed under exact colimits. -/
theorem IntegralEquivalence.of_colimit (hc : IsColimit c) (hd : IsColimit d)
    (φ : F ⟶ G) (f : c.pt ⟶ d.pt)
    (h : ∀ j, c.ι.app j ≫ f = φ.app j ≫ d.ι.app j)
    (hφ : ∀ j, IntegralEquivalence (φ.app j)) : IntegralEquivalence f := by
  apply IntegralEquivalence.of_slice
  intro Q p hp
  have := preserves_colimits p J
  have : PreservesColimitsOfShape J integralChains.{u} := chains_preserve_colimits _ _
  let T := baseChange p ⋙ integralChains
  let a := overMap f (f ≫ 𝟙 d.pt) (𝟙 d.pt) rfl
  let θ := sliceTransformation (c := c) (d := d) φ f h
  refine Cell.quasiIso_colimit (Functor.whiskerRight θ T)
    (fun j ↦ IntegralEquivalence.baseChange_map hp (θ.app j) (hφ j))
    (isColimitOfPreserves T (Over.isColimitLiftCocone c (f ≫ 𝟙 d.pt) hc))
    (isColimitOfPreserves T (Over.isColimitLiftCocone d (𝟙 d.pt) hd))
    (T.map a) ?_
  intro j
  exact (T.map_comp _ _).symm.trans ((T.congr_map (Over.OverMorphism.ext (h j))).trans
    (T.map_comp _ _))

/-- The realization comparison passes to exact colimits preserved by singular realization. -/
theorem RealizationComparison.of_colimit (hc : IsColimit c)
    (hd : IsColimit ((SSet.toTop ⋙ TopCat.toSSet).mapCocone c))
    (h : ∀ j, RealizationComparison (F.obj j)) : RealizationComparison c.pt :=
  IntegralEquivalence.of_colimit hc hd (Functor.whiskerLeft F sSetTopAdj.unit)
    (sSetTopAdj.unit.app c.pt) (fun j ↦ sSetTopAdj.unit.naturality (c.ι.app j)) h

end EtaleHomotopy.CartesianCover
