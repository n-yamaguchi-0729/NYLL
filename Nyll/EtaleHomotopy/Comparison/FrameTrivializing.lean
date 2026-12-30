/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.SliceSheafification
public import Nyll.EtaleHomotopy.Comparison.Frame

/-!
# Trivializing sections of a sheaf

Coordinates identify the restriction of a sheaf to a slice with the
product of copies of its fiber. Comparing with a single model computes
the trivializing sections of other sheaves with this fiber.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy.EtaleFrame

open SliceNeighborhood

variable {X : SimplicialObject Scheme.{u}} {C : Type*} [Category* C]
  {F G : (EtaleOpen X)ᵒᵖ ⥤ C} {W : EtaleOpen X} {A : C}
  (e : EtaleFrame F W A) (d : EtaleFrame G W A)

@[reassoc]
theorem const_map {V : EtaleOpen X} (p : V ⟶ W) :
    e.const (𝟙 W) ≫ F.map p.op = e.const p := by
  refine e.hom_ext p fun x ↦ ?_
  have h := e.naturality p (𝟙 W) x
  rw [Category.comp_id] at h
  erw [Category.assoc, h, e.const_eval, e.const_eval]

/-- A frame determines the arrow from the constant presheaf on the slice. -/
abbrev constCone : (Functor.const (Over W)ᵒᵖ).obj A ⟶ (Over.forget W).op ⋙ F :=
  sectionCone (e.const (𝟙 W))

@[reassoc]
theorem constCone_eval (V : (Over W)ᵒᵖ) (x : ConnectedComponents V.unop.left.left) :
    e.constCone.app V ≫ e.eval V.unop.hom x = 𝟙 A :=
  (congrArg (· ≫ e.eval V.unop.hom x) (e.const_map V.unop.hom)).trans (e.const_eval _ _)

/-- Compare two framed presheaves on the localized site. -/
def compareOnSlice :
    (Over.forget W).op ⋙ F ≅ (Over.forget W).op ⋙ G := by
  let a (V : (Over W)ᵒᵖ) : F.obj (op V.unop.left) ≅ G.obj (op V.unop.left) :=
    (e.isLimit V.unop.hom).conePointUniqueUpToIso (d.isLimit V.unop.hom)
  have ha (V : (Over W)ᵒᵖ) (x : ConnectedComponents V.unop.left.left) :
      (a V).hom ≫ d.eval V.unop.hom x = e.eval V.unop.hom x :=
    (e.isLimit V.unop.hom).conePointUniqueUpToIso_hom_comp
      (d.isLimit V.unop.hom) (Discrete.mk x)
  refine NatIso.ofComponents a ?_
  intro V T i
  refine d.hom_ext T.unop.hom fun x ↦ ?_
  have h := d.naturality i.unop.left V.unop.hom x
  rw [Over.w i.unop] at h
  erw [Category.assoc, Category.assoc, h, ha, ha]
  have h' := e.naturality i.unop.left V.unop.hom x
  rw [Over.w i.unop] at h'
  exact h'

theorem constCone_compare :
    e.constCone ≫ (e.compareOnSlice d).hom = d.constCone := by
  refine NatTrans.ext (funext fun V ↦ d.hom_ext V.unop.hom fun x ↦ ?_)
  have h : (e.compareOnSlice d).hom.app V ≫ d.eval V.unop.hom x = e.eval V.unop.hom x :=
    (e.isLimit V.unop.hom).conePointUniqueUpToIso_hom_comp
      (d.isLimit V.unop.hom) (Discrete.mk x)
  erw [NatTrans.comp_app, Category.assoc, h, constCone_eval, constCone_eval]

/-- The property of inducing the constant sheaf can be checked on one model. -/
theorem W_constCone (hd : ((etaleTopology X).over W).W d.constCone) :
    ((etaleTopology X).over W).W e.constCone := by
  rw [← d.constCone_compare e]
  exact ((etaleTopology X).over W).W.comp_mem _ _ hd
    (((etaleTopology X).over W).W.of_isIso _)

variable {R S : Sheaf (etaleTopology X) C}

/-- Given a framed model, every section inducing a sheaf isomorphism
yields a frame with exactly that constant section. -/
theorem exists_of_trivializing (m : EtaleFrame S.obj W A)
    (hm : ((etaleTopology X).over W).W m.constCone) (p : A ⟶ R.obj.obj (op W))
    (hp : ((etaleTopology X).over W).W (sectionCone p)) :
    ∃ e : EtaleFrame R.obj W A, e.const (𝟙 W) = p := by
  let R' := ((etaleTopology X).overPullback C W).obj R
  let S' := ((etaleTopology X).overPullback C W).obj S
  obtain ⟨a, ha⟩ := (hp S'.obj S'.property).surjective m.constCone
  obtain ⟨b, hb⟩ := (hm R'.obj R'.property).surjective (sectionCone p)
  change sectionCone p ≫ a = m.constCone at ha
  change m.constCone ≫ b = sectionCone p at hb
  let i : R'.obj ≅ S'.obj := {
    hom := a
    inv := b
    hom_inv_id := (hp _ R'.property).injective (by
      change sectionCone p ≫ a ≫ b = sectionCone p ≫ 𝟙 _
      erw [← Category.assoc, ha, hb, Category.comp_id])
    inv_hom_id := (hm _ S'.property).injective (by
      change m.constCone ≫ b ≫ a = m.constCone ≫ 𝟙 _
      erw [← Category.assoc, hb, ha, Category.comp_id]) }
  let e : EtaleFrame R.obj W A := {
    eval q x := a.app (op (Over.mk q)) ≫ m.eval q x
    isLimit := fun q ↦ IsLimit.ofIsoLimit (m.isLimit q)
      (Cone.ext (i.app (op (Over.mk q))).symm (fun x ↦
        ((i.app (op (Over.mk q))).inv_hom_id_assoc (m.eval q x.as)).symm))
    naturality := fun g q x ↦ by
      let j : Over.mk (g ≫ q) ⟶ Over.mk q := Over.homMk g
      exact (a.naturality_assoc j.op (m.eval (g ≫ q) x)).trans
        (congrArg (a.app (op (Over.mk q)) ≫ ·) (m.naturality g q x)) }
  refine ⟨e, e.hom_ext (𝟙 W) fun x ↦ ?_⟩
  let V := op (Over.mk (𝟙 W))
  have h : p ≫ a.app V = m.constCone.app V := by
    have h' := NatTrans.congr_app ha V
    change (p ≫ R.obj.map (𝟙 W).op) ≫ a.app V = _ at h'
    erw [op_id, R.obj.map_id, Category.comp_id] at h'
    exact h'
  rw [e.const_eval]
  exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ m.eval (𝟙 W) x) h).trans
    (m.constCone_eval V x))).symm

end EtaleHomotopy.EtaleFrame
