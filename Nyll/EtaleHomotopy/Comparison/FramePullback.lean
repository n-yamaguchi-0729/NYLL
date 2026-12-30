/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.FrameTrivializing
public import Nyll.EtaleHomotopy.Comparison.TypeFrame
public import Nyll.EtaleHomotopy.Site.SiteFlat
public import Nyll.EtaleHomotopy.Site.SiteAdjunction

/-!
# Inverse image of a framed sheaf

On a locally noetherian scheme, functions on connected components
provide a model of the constant sheaf. The unit of inverse image sends
a frame's constant section to a trivializing section over the pulled
back open.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy.EtaleFrame

open SliceNeighborhood Comparison

variable {X Y : SimplicialObject Scheme.{u}} {C : Type*} [Category* C]

/-- A framed model of the constant sheaf on the given slice. -/
def HasFrameModel (W : EtaleOpen X) (A : C) : Prop :=
  ∃ (F : Sheaf (etaleTopology X) C) (e : EtaleFrame F.obj W A),
    ((etaleTopology X).over W).W e.constCone

section

variable [LocallyNoetherianLevels X] (W : EtaleOpen X)

theorem frameModelForTypes (S : Type (u + 1)) : HasFrameModel W S := by
  let F := (componentTypeSheaf X).obj S
  let e : EtaleFrame F.obj W S := {
    eval := fun {_} _ x ↦ ↾fun v ↦ v x
    isLimit := fun {V} _ ↦
      (Types.productLimitCone.{u, u + 1} (fun _ : ConnectedComponents V.left ↦ S)).isLimit
    naturality := fun _ _ _ ↦ rfl }
  refine ⟨F, e, ?_⟩
  have h : e.constCone =
      Functor.whiskerLeft (Over.forget W).op ((constantTypeToComponent X).app S) := by
    refine NatTrans.ext (funext fun V ↦ e.hom_ext V.unop.hom fun x ↦ ?_)
    exact e.constCone_eval V x
  rw [h]
  exact W_over W (((etaleTopology X).W_iff_isLocallyBijective _).mpr
    (constantTypeToComponent_bijective X S))

theorem frameModelForAbelian (A : Ab.{u + 1}) : HasFrameModel W A := by
  let F := (componentSheafFunctor X).obj A
  let e : EtaleFrame F.obj W A := {
    eval := fun {_} _ x ↦ functionEval (fun _ ↦ A) x
    isLimit := fun {V} _ ↦ functionFanIsLimit (fun _ : ConnectedComponents V.left ↦ A)
    naturality := fun _ _ _ ↦ rfl }
  refine ⟨F, e, ?_⟩
  have h : e.constCone =
      Functor.whiskerLeft (Over.forget W).op ((constantToComponentSections X).app A) := by
    refine NatTrans.ext (funext fun V ↦ e.hom_ext V.unop.hom fun x ↦ ?_)
    exact e.constCone_eval V x
  rw [h]
  exact W_over W (((etaleTopology X).W_iff_isLocallyBijective _).mpr
    ⟨constantToComponentSections_isLocallyInjective X A,
      constantToComponentSections_isLocallySurjective X A⟩)

end

variable (f : Y ⟶ X) {W : EtaleOpen X} {A : C} {F : Sheaf (etaleTopology X) C}
  [HasColimitsOfSize.{u, u + 1} C] [HasWeakSheafify (etaleTopology Y) C]

/-- The inverse image unit on sections is the Kan extension unit followed
by the sheafification map. -/
theorem siteUnit_hom :
    ((siteAdjunction f C).unit.app F).hom =
      pullUnit (K := etaleTopology Y) (siteMap f) F.obj := by
  let a := (siteMap f).op.lanAdjunction C
  let b := sheafificationAdjunction (etaleTopology Y) C
  refine ((a.comp b).map_restrictFullyFaithful_unit_app
    (L := sitePullback f C) (R := sitePushforward f C)
    (fullyFaithfulSheafToPresheaf (etaleTopology X) C)
    (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _) F).trans ?_
  simp only [Iso.refl_hom, NatTrans.id_app,
    Adjunction.comp_unit_app, a, Functor.lanAdjunction_unit]
  erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id]
  rfl

/-- A frame pulls back with its specified constant section. -/
theorem has_pulled_frame [HasLimitsOfSize.{u, u + 1} C]
    [HasWeakSheafify ((etaleTopology Y).over ((siteMap f).obj W)) C]
    (e : EtaleFrame F.obj W A)
    (h : HasFrameModel W A) (h' : HasFrameModel (SiteMap.obj f W) A) :
    ∃ d : EtaleFrame ((sitePullback f C).obj F).obj (SiteMap.obj f W) A,
      d.const (𝟙 _) = e.const (𝟙 _) ≫ ((siteAdjunction f C).unit.app F).hom.app (op W) := by
  obtain ⟨_, m, hm⟩ := h
  obtain ⟨_, m', hm'⟩ := h'
  refine exists_of_trivializing m' hm' _ ?_
  rw [siteUnit_hom]
  exact W_sectionCone_pull (siteMap f) (K := etaleTopology Y)
    (e.const (𝟙 W)) (e.W_constCone m hm)

end EtaleHomotopy.EtaleFrame
