/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.BaseChangeSection
public import Nyll.EtaleHomotopy.Descent.RefinementRigidDelta

/-!
# Pullback on the rigid diagrams of sections

Rigid pullback fixes the indexing functor. The maps on diagonal
cochains therefore induce maps on cohomology followed by canonical
reindexing on the filtered colimit.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open HomologicalComplex

universe u

namespace EtaleHomotopy.HRR

open SimplicialHypercover

variable {P : PointFamily.{u}} {X Y : P.Base} (f : Y ⟶ X)

/-- The comparison over a given stage after forgetting the markings. -/
abbrev ordinaryPullMap (U : HRR P X.obj) :
    (ordinary Y (pull f.hom U)).Hom (ordinary X U) f.hom :=
  (pullMap f.hom U).toHypercover (PointFamily.covers_levels Y) (PointFamily.covers_levels X)

theorem ordinaryPullMap_naturality {V U : HRR P X.obj} (j : V ⟶ U) :
    ((forget Y).map ((baseChange P f.hom).map j)).down.diagonal ≫
        (ordinaryPullMap f U).diagonal =
      (ordinaryPullMap f V).diagonal ≫ ((forget X).map j).down.diagonal :=
  congrArg (fun a : (pull f.hom V).OverHom U f.hom ↦
    diagonalMap (X := Y) (Y := X) a)
    (Subsingleton.elim (precomp ((baseChange P f.hom).map j) (pullMap f.hom U))
      (postcomp (pullMap f.hom V) j))

/-- The presheaf δ-functor on the rigid index category. -/
abbrev presheafDelta (X : P.Base) :
    DeltaFunctor ((EtaleOpen X.obj)ᵒᵖ ⥤ Ab.{u + 1}) Ab.{u + 1} :=
  (presheafRefinementComplex X.obj Ab.{u + 1}).reindexedDelta (toSimplicialHR X)

/-- The diagram of section cohomology on rigid hypercovers. -/
abbrev presheafDiagram (X : P.Base) (F : (EtaleOpen X.obj)ᵒᵖ ⥤ Ab.{u + 1}) (n : ℕ) :
    (HRR P X.obj)ᵒᵖ ⥤ Ab.{u + 1} :=
  (toSimplicialHR X).op ⋙ SimplicialHR.sectionCohomology F n

/-- The canonical map into its filtered colimit. -/
abbrev presheafι (X : P.Base) (F : (EtaleOpen X.obj)ᵒᵖ ⥤ Ab.{u + 1}) (n : ℕ)
    (U : HRR P X.obj) :
    ((sectionCochains F).obj (op (ordinary X U))).homology n ⟶
      ((presheafDelta X).functor n).obj F :=
  colimit.ι (presheafDiagram X F n) (op U)

variable {F F' : (EtaleOpen X.obj)ᵒᵖ ⥤ Ab.{u + 1}}
  {G : (EtaleOpen Y.obj)ᵒᵖ ⥤ Ab.{u + 1}}
  (η : F ⟶ (siteMap f.hom).op ⋙ G) (n : ℕ)

/-- Pullback on section cohomology at each stage. -/
def pullSectionDiagram :
    presheafDiagram X F n ⟶ (baseChange P f.hom).op ⋙ presheafDiagram Y G n where
  app U := homologyMap ((ordinaryPullMap f U.unop).pullSectionCochains η) n
  naturality U V j := by
    let H := homologyFunctor Ab.{u + 1} (ComplexShape.up ℕ) n
    exact (H.map_commSq (CommSq.mk ((ordinaryPullMap f V.unop).pullSectionCochains_naturality η
      (ordinaryPullMap f U.unop) _ _ (ordinaryPullMap_naturality f j.unop)))).w

/-- Map on rigid hypercover cohomology induced by a section map. -/
def pullPresheafCohomology :
    ((presheafDelta X).functor n).obj F ⟶ ((presheafDelta Y).functor n).obj G :=
  colim.map (pullSectionDiagram f η n) ≫
    colimit.pre (presheafDiagram Y G n) (baseChange P f.hom).op

@[reassoc]
theorem ι_pullPresheafCohomology (U : HRR P X.obj) :
    presheafι X F n U ≫ pullPresheafCohomology f η n =
      homologyMap ((ordinaryPullMap f U).pullSectionCochains η) n ≫
        presheafι Y G n (pull f.hom U) :=
  (colimit.ι_map_assoc (pullSectionDiagram f η n) (op U)
    (colimit.pre (presheafDiagram Y G n) (baseChange P f.hom).op)).trans
      (congrArg ((pullSectionDiagram f η n).app (op U) ≫ ·) (colimit.ι_pre _ _ _))

@[reassoc]
theorem ι_presheafDelta_map (X : P.Base) {F F' : (EtaleOpen X.obj)ᵒᵖ ⥤ Ab.{u + 1}}
    (l : F ⟶ F') (U : HRR P X.obj) :
    presheafι X F n U ≫ ((presheafDelta X).functor n).map l =
      homologyMap ((sectionCochainsMap l).app (op (ordinary X U))) n ≫ presheafι X F' n U :=
  ι_colimMap (Functor.whiskerLeft (toSimplicialHR X).op
    ((presheafRefinementComplex X.obj Ab.{u + 1}).cohomologyMap n l)) (op U)

@[reassoc]
theorem ι_presheafDelta_δ (X : P.Base) {S : ShortComplex ((EtaleOpen X.obj)ᵒᵖ ⥤ Ab.{u + 1})}
    (hS : S.ShortExact) (U : HRR P X.obj) :
    presheafι X S.X₃ n U ≫ (presheafDelta X).δ hS n =
      ((presheafRefinementComplex X.obj Ab.{u + 1}).exact hS
        (op (ordinary X U))).δ n (n + 1) rfl ≫ presheafι X S.X₁ (n + 1) U :=
  ι_colimMap (Functor.whiskerLeft (toSimplicialHR X).op
    ((presheafRefinementComplex X.obj Ab.{u + 1}).δ n hS)) (op U)

end EtaleHomotopy.HRR
