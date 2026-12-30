/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.NaiveRestriction
public import Nyll.EtaleHomotopy.Relative.Initial
public import Nyll.EtaleHomotopy.Descent.RefinementPresheaf

/-!
# Cohomology of the naive diagrams

Sections on the selected components give a cochain complex functorial
in the relative hypercover. Cohomology descends to the relative homotopy
category. On presheaves its filtered colimit is a cohomological δ-functor.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite AlgebraicTopology
open scoped Simplicial

universe u

namespace EtaleHomotopy.RelativeHypercover

variable {X Y T : Scheme.{u}} (x : T ⟶ X) (f : X ⟶ Y) [IsLocallyNoetherian Y] (t : T)

/-- The selected étale simplices in the small site, functorial under refinements. -/
def naiveLevels : RelativeHypercover x f ⥤ SimplicialObject X.Etale where
  obj U := (U.naiveDiagram t).levels
  map a := (naiveMap t a).levels
  map_id U := NatTrans.ext (funext fun n => MorphismProperty.Over.Hom.ext
    (naiveMap_id t U n.unop.len))
  map_comp a b := NatTrans.ext (funext fun n => MorphismProperty.Over.Hom.ext
    (naiveMap_comp t a b n.unop.len))

variable (F : X.Etaleᵒᵖ ⥤ Ab.{u + 1})

/-- The alternating cochain complexes of the selected étale simplices. -/
def naiveCochains : (RelativeHypercover x f)ᵒᵖ ⥤ CochainComplex Ab.{u + 1} ℕ :=
  (naiveLevels x f t ⋙ (SimplicialObject.whiskering _ _).obj F.rightOp ⋙
    alternatingFaceMapComplex _).op ⋙ HomologicalComplex.unopFunctor _ (ComplexShape.down ℕ)

variable {x f}

theorem naiveCochains_d (U : RelativeHypercover x f) (n : ℕ) :
    ((naiveCochains x f t F).obj (op U)).d n (n + 1) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • F.map ((U.naiveDiagram t).levels.δ i).op := by
  change (((alternatingFaceMapComplex _).obj
    ((U.naiveDiagram t).levels ⋙ F.rightOp)).d (n + 1) n).unop = _
  rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, unop_sum]
  rfl

variable (x f) {F} {G : X.Etaleᵒᵖ ⥤ Ab.{u + 1}}

/-- Change of coefficients on the relative stage diagrams. -/
def naiveCochainsMap (α : F ⟶ G) : naiveCochains x f t F ⟶ naiveCochains x f t G where
  app U := (HomologicalComplex.unopFunctor _ (ComplexShape.down ℕ)).map
    ((alternatingFaceMapComplex _).map
      (Functor.whiskerLeft (U.unop.naiveDiagram t).levels α.rightOp)).op
  naturality _ _ a := by
    apply HomologicalComplex.Hom.ext
    funext n
    exact α.naturality ((naiveMap t a.unop).levels.app (op ⦋n⦌)).op

/-- Cochains as a functor of the presheaf of coefficients. -/
def naiveCochainsFunctor :
    (X.Etaleᵒᵖ ⥤ Ab.{u + 1}) ⥤ (RelativeHypercover x f)ᵒᵖ ⥤ CochainComplex Ab.{u + 1} ℕ where
  obj := naiveCochains x f t
  map := naiveCochainsMap x f t
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (naiveCochainsFunctor x f t).Additive where
  map_add {_ _} _ _ := NatTrans.ext (funext fun _ => HomologicalComplex.Hom.ext
    (funext fun _ => rfl))

/-- The cochain diagram with exactness and invariance under relative homotopies. -/
def naiveRefinementComplex :
    RefinementComplex (homotopyRel x f) (X.Etaleᵒᵖ ⥤ Ab.{u + 1}) Ab.{u + 1} where
  functor := naiveCochainsFunctor x f t
  exact hS U := HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n =>
    hS.map_of_exact ((evaluation _ _).obj (op ((U.unop.naiveDiagram t).levelOpen n)))
  invariant F n {_ _} _ _ h := h.elim fun H =>
    (((H.naive t).levels.whiskerRight F.rightOp).toChainHomotopy.unop).homologyMap_eq n

/-- Cohomology of the naive fiber diagrams with presheaf coefficients. -/
def naivePresheafDelta : DeltaFunctor (X.Etaleᵒᵖ ⥤ Ab.{u + 1}) Ab.{u + 1} :=
  (naiveRefinementComplex x f t).colimitDelta

end EtaleHomotopy.RelativeHypercover
