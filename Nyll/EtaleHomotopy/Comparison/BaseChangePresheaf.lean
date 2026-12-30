/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.BaseChangeDiagram

/-!
# Compatibility of presheaf pullback with the long exact sequence

A morphism of short complexes to a direct image induces a map of
the cochain short complexes at every rigid stage. Consequently
pullback on rigid hypercover cohomology commutes with connecting maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open HomologicalComplex

universe u

namespace EtaleHomotopy.HRR

open SimplicialHypercover

variable {P : PointFamily.{u}} {X Y : P.Base} (f : Y ⟶ X)
  {F F' : (EtaleOpen X.obj)ᵒᵖ ⥤ Ab.{u + 1}}
  {G G' : (EtaleOpen Y.obj)ᵒᵖ ⥤ Ab.{u + 1}}

private theorem square_of_stage {C : Type*} [Category* C]
    {A B D E A' B' D' E' : C} {a : A ⟶ A'} {b : B ⟶ B'} {d : D ⟶ D'} {e : E ⟶ E'}
    {w : A ⟶ B} {x : B ⟶ E} {y : A ⟶ D} {z : D ⟶ E}
    {w' : A' ⟶ B'} {x' : B' ⟶ E'} {y' : A' ⟶ D'} {z' : D' ⟶ E'}
    (hw : a ≫ w' = w ≫ b) (hx : b ≫ x' = x ≫ e)
    (hy : a ≫ y' = y ≫ d) (hz : d ≫ z' = z ≫ e) (q : w ≫ x = y ≫ z) :
    a ≫ w' ≫ x' = a ≫ y' ≫ z' := by
  rw [← Category.assoc, hw, Category.assoc, hx, ← Category.assoc a, hy,
    Category.assoc, hz, ← Category.assoc, q, Category.assoc]

theorem pullPresheafCohomology_comm (n : ℕ) (l : F ⟶ F') (r : G ⟶ G')
    (η : F ⟶ (siteMap f.hom).op ⋙ G) (η' : F' ⟶ (siteMap f.hom).op ⋙ G')
    (h : l ≫ η' = η ≫ Functor.whiskerLeft (siteMap f.hom).op r) :
    ((presheafDelta X).functor n).map l ≫ pullPresheafCohomology f η' n =
      pullPresheafCohomology f η n ≫ ((presheafDelta Y).functor n).map r := by
  apply colimit.hom_ext (F := presheafDiagram X F n)
  intro U
  let H := homologyFunctor Ab.{u + 1} (ComplexShape.up ℕ) n
  let φ := ordinaryPullMap f U.unop
  have q := (H.map_commSq (CommSq.mk (φ.pullSectionCochains_comm η η' l r h))).w
  exact square_of_stage (ι_presheafDelta_map n X l U.unop)
    (ι_pullPresheafCohomology f η' n U.unop) (ι_pullPresheafCohomology f η n U.unop)
    (ι_presheafDelta_map n Y r (pull f.hom U.unop)) q

variable {S : ShortComplex ((EtaleOpen X.obj)ᵒᵖ ⥤ Ab.{u + 1})}
  {T : ShortComplex ((EtaleOpen Y.obj)ᵒᵖ ⥤ Ab.{u + 1})}
  (η : S ⟶ T.map ((Functor.whiskeringLeft _ _ _).obj (siteMap f.hom).op))

/-- A morphism of short complexes of diagonal cochains before taking colimits. -/
def pullSectionShortComplex (U : HRR P X.obj) :
    S.map (sectionCochainsFunctor X.obj Ab.{u + 1} ⋙
        (evaluation _ _).obj (op (ordinary X U))) ⟶
      T.map (sectionCochainsFunctor Y.obj Ab.{u + 1} ⋙
        (evaluation _ _).obj (op (ordinary Y (pull f.hom U)))) where
  τ₁ := (ordinaryPullMap f U).pullSectionCochains η.τ₁
  τ₂ := (ordinaryPullMap f U).pullSectionCochains η.τ₂
  τ₃ := (ordinaryPullMap f U).pullSectionCochains η.τ₃
  comm₁₂ := ((ordinaryPullMap f U).pullSectionCochains_comm η.τ₁ η.τ₂ S.f T.f
    η.comm₁₂.symm).symm
  comm₂₃ := ((ordinaryPullMap f U).pullSectionCochains_comm η.τ₂ η.τ₃ S.g T.g
    η.comm₂₃.symm).symm

theorem pullPresheafCohomology_δ (hS : S.ShortExact) (hT : T.ShortExact) (n : ℕ) :
    pullPresheafCohomology f η.τ₃ n ≫ (presheafDelta Y).δ hT n =
      (presheafDelta X).δ hS n ≫ pullPresheafCohomology f η.τ₁ (n + 1) := by
  apply colimit.hom_ext (F := presheafDiagram X S.X₃ n)
  intro U
  have q := (HomologySequence.δ_naturality (pullSectionShortComplex f η U.unop)
    ((presheafRefinementComplex X.obj Ab.{u + 1}).exact hS (op (ordinary X U.unop)))
    ((presheafRefinementComplex Y.obj Ab.{u + 1}).exact hT
      (op (ordinary Y (pull f.hom U.unop)))) n (n + 1) rfl).symm
  exact square_of_stage (ι_pullPresheafCohomology f η.τ₃ n U.unop)
    (ι_presheafDelta_δ n Y hT (pull f.hom U.unop)) (ι_presheafDelta_δ n X hS U.unop)
    (ι_pullPresheafCohomology f η.τ₁ (n + 1) U.unop) q

end EtaleHomotopy.HRR
