/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Covering.Basic
public import Mathlib.CategoryTheory.Limits.VanKampen
public import Mathlib.CategoryTheory.Limits.Types.Colimits

/-!
# Universality of colimits of simplicial sets

Colimits of sets are preserved by base change. To descend a cocone
upstairs, send a point downstairs to the graph of the cocone on the
fiber over that point. These graphs descend along the original colimit
and determine a single map upstairs. Evaluation extends the result to
simplicial sets.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe u v w

namespace EtaleHomotopy.CartesianCover

variable {J : Type w} [Category.{v} J]

section Types

variable {F F' : J ⥤ Type u} {c : Cocone F} {c' : Cocone F'}
  (α : F' ⟶ F) (p : c'.pt ⟶ c.pt)
  (h : ∀ j, IsPullback (c'.ι.app j) (α.app j) p (c.ι.app j))

include h in
private theorem fiber_surjective (hc : IsColimit c) (y : c'.pt) :
    ∃ j x, c'.ι.app j x = y := by
  obtain ⟨j, z, hz⟩ := Types.jointly_surjective_of_isColimit hc (p y)
  obtain ⟨x, hx, -⟩ := Types.exists_of_isPullback (h j) y z hz.symm
  exact ⟨j, x, hx⟩

private def graphs (d : Cocone F') (j : J) (x : F.obj j) : Set (c'.pt × d.pt) :=
  {z | ∃ y, α.app j y = x ∧ c'.ι.app j y = z.1 ∧ d.ι.app j y = z.2}

private def graphCocone (d : Cocone F') (hα : NatTrans.Equifibered α) : Cocone F where
  pt := Set (c'.pt × d.pt)
  ι :=
    { app j := TypeCat.ofHom (graphs (c' := c') α d j)
      naturality := by
        intro i j f
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        change graphs (c' := c') α d j (F.map f x) = graphs (c' := c') α d i x
        refine Set.ext fun z ↦ ?_
        constructor
        · rintro ⟨y, ey, hy, ky⟩
          obtain ⟨t, et, ht⟩ := Types.exists_of_isPullback (hα f) y x ey
          refine ⟨t, ht, ?_, ?_⟩
          · exact (ConcreteCategory.congr_hom (c'.w f) t).symm.trans
              ((congrArg (c'.ι.app j) et).trans hy)
          · exact (ConcreteCategory.congr_hom (d.w f) t).symm.trans
              ((congrArg (d.ι.app j) et).trans ky)
        · rintro ⟨y, rfl, hy, ky⟩
          exact ⟨F'.map f y, α.naturality_apply f y,
            (ConcreteCategory.congr_hom (c'.w f) y).trans hy,
            (ConcreteCategory.congr_hom (d.w f) y).trans ky⟩ }

/-- Colimits of arbitrary diagrams of types are universal. -/
theorem universal_types (hc : IsColimit c) : IsUniversalColimit c := by
  intro F' c' α p _ hα h
  have ex := fiber_surjective α p h hc
  choose i z hz using ex
  refine ⟨⟨fun d ↦ TypeCat.ofHom fun y ↦ d.ι.app (i y) (z y), ?_, ?_⟩⟩
  · intro d j
    refine ConcreteCategory.hom_ext _ _ fun t ↦ ?_
    let y := c'.ι.app j t
    let k := graphCocone (c' := c') α d hα
    have e (l : J) (x : F'.obj l) :
        hc.desc k (p (c'.ι.app l x)) = graphs (c' := c') α d l (α.app l x) :=
      (congrArg (hc.desc k) (ConcreteCategory.congr_hom (h l).w x)).trans
        (ConcreteCategory.congr_hom (hc.fac k l) _)
    have mem : (y, d.ι.app (i y) (z y)) ∈ graphs (c' := c') α d j (α.app j t) := by
      have e' := e (i y) (z y)
      rw [hz y] at e'
      rw [← e j t, e']
      exact ⟨z y, rfl, hz y, rfl⟩
    obtain ⟨a, ha, ea, ka⟩ := mem
    have he : a = t := Types.ext_of_isPullback (h j) ea ha
    exact ka.symm.trans (congrArg (d.ι.app j) he)
  · intro d m hm
    exact ConcreteCategory.hom_ext _ _ fun y ↦
      (congrArg m (hz y).symm).trans (ConcreteCategory.congr_hom (hm (i y)) (z y))

end Types

/-- Every pointwise colimit of simplicial sets is universal. -/
theorem universal_colimit [HasColimitsOfShape J (Type u)]
    {F : J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c) : IsUniversalColimit c := by
  intro F' c' α p w hα h
  refine ⟨evaluationJointlyReflectsColimits _ fun m ↦ ?_⟩
  let E := (evaluation SimplexCategoryᵒᵖ (Type u)).obj m
  refine (universal_types (isColimitOfPreserves E hc) (E.mapCocone c')
    (Functor.whiskerRight α E) (E.map p) ?_ (hα.whiskerRight E) (fun j ↦ (h j).map E)).some
  exact NatTrans.ext (funext fun j ↦ NatTrans.congr_app (NatTrans.congr_app w j) m)

end EtaleHomotopy.CartesianCover
