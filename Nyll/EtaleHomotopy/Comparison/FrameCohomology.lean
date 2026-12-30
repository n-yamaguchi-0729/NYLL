/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.RefinedIsomorphism
public import Nyll.EtaleHomotopy.Comparison.LocalDiagram

/-!
# Cohomology in a chosen frame

The comparison in each degree commutes both with strict pullback
and with a change of the map to the original hypercover.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology Opposite

universe u

namespace EtaleHomotopy.Comparison

open EtaleFrame SimplicialHypercover

/-- Simplicial cohomology of a cosimplicial group, lifted to the site universe. -/
abbrev liftedCosimplicialCohomology (n : ℕ) : CosimplicialObject Ab.{u} ⥤ Ab.{u + 1} :=
  alternatingCofaceMapComplex Ab.{u} ⋙
    HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) n ⋙ liftAb

/-- Simplicial cohomology as a functor of the local coefficient system. -/
abbrev liftedLocalCohomology (K : SSet.{u}) (n : ℕ) :
    LocalSystem K Ab.{u} ⥤ Ab.{u + 1} :=
  LocalSystem.cosimplicialFunctor K Ab.{u} ⋙ liftedCosimplicialCohomology n

variable {X : SimplicialObject Scheme.{u}} [LocallyNoetherianLevels X]
  {U V W : SimplicialHypercover X} {F : (EtaleOpen X)ᵒᵖ ⥤ Ab.{u + 1}}
  {A : Ab.{u}} (e : EtaleFrame F U.vertexOpen (liftAb.obj A)) (a b : V ⟶ U) (n : ℕ)

/-- Compare one local cohomology group with cohomology of sections. -/
def frameCohomologyIso :
    (liftedLocalCohomology _ n).obj (refinedSystem liftAb e a) ≅
      ((sectionCochains F).obj (op V)).homology n :=
  (liftedHomologyIso n).app (refinedSystem liftAb e a).cochains ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (localCochainsIso liftAb e a)

private theorem frameCohomologyIso_naturality (c : W ⟶ U)
    (p : (refinedSystem liftAb e a).cosimplicial ⟶ (refinedSystem liftAb e c).cosimplicial)
    (q : (sectionCochains F).obj (op V) ⟶ (sectionCochains F).obj (op W))
    (h : liftedCochains.map ((alternatingCofaceMapComplex Ab.{u}).map p) ≫
        (localCochainsIso liftAb e c).hom = (localCochainsIso liftAb e a).hom ≫ q) :
    (liftedCosimplicialCohomology n).map p ≫ (frameCohomologyIso e c n).hom =
      (frameCohomologyIso e a n).hom ≫ HomologicalComplex.homologyMap q n := by
  let H := HomologicalComplex.homologyFunctor Ab.{u + 1} (ComplexShape.up ℕ) n
  let k := (alternatingCofaceMapComplex Ab.{u}).map p
  refine ((liftedHomologyIso n).hom.naturality_assoc k
    (H.map (localCochainsIso liftAb e c).hom)).trans ?_
  erw [← H.map_comp, h, H.map_comp, ← Category.assoc]

theorem frameCohomologyIso_refine (g : W ⟶ V) {c : W ⟶ U} (h : g ≫ a = c)
    (k : components.map g.down.diagonal ≫ components.map a.down.diagonal =
      components.map c.down.diagonal) :
    (liftedCosimplicialCohomology n).map
        ((frameSystem U liftAb e).pullAlong (components.map g.down.diagonal) k) ≫
        (frameCohomologyIso e c n).hom = (frameCohomologyIso e a n).hom ≫
      HomologicalComplex.homologyMap ((sectionCochains F).map g.op) n :=
  frameCohomologyIso_naturality e a n c _ _ (localCochainsIso_refine liftAb e a g h k)

theorem frameCohomologyIso_reframe :
    (liftedLocalCohomology _ n).map (refinedSystemHom liftAb e a b) ≫
      (frameCohomologyIso e b n).hom = (frameCohomologyIso e a n).hom := by
  let p := LocalSystem.changeMap (refinedSystemHom liftAb e a b)
  have h : liftedCochains.map ((alternatingCofaceMapComplex Ab.{u}).map p) ≫
      (localCochainsIso liftAb e b).hom = (localCochainsIso liftAb e a).hom ≫ 𝟙 _ := by
    rw [Category.comp_id]
    apply HomologicalComplex.Hom.ext
    funext j
    exact frameSections_reframe liftAb e a b (.mk j)
  exact (frameCohomologyIso_naturality e a n b p _ h).trans (by
    rw [HomologicalComplex.homologyMap_id, Category.comp_id])

end EtaleHomotopy.Comparison
