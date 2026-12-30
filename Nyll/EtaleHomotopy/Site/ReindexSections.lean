/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.Reindex
public import Nyll.EtaleHomotopy.Site.Whole
public import Mathlib.CategoryTheory.Limits.Final

/-!
# Restricting global sections to a final diagram

The inclusion of the whole levels is right adjoint to projection. It
therefore detects finality after reindexing. The equivalence of cones
along the opposite functor identifies sections under the canonical
comparison for constant sheaves.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

open EtaleOpen

variable {J K : Type} [SmallCategory J] [SmallCategory K]
  (X : J ⥤ Scheme.{u}) (a : K ⥤ J)

instance [a.Final] : (reindexOpen X a).Final := by
  have : (whole (a ⋙ X) ⋙ reindexOpen X a).Final :=
    inferInstanceAs (a ⋙ whole X).Final
  exact Functor.final_of_final_comp (whole (a ⋙ X)) _

section

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  (f : A ⥤ B) [f.Initial] (F : B ⥤ C) (R : C)

/-- A cone with specified vertex extends uniquely across an initial functor. -/
def sectionReindexEquiv :
    ((Functor.const B).obj R ⟶ F) ≃ ((Functor.const A).obj R ⟶ f ⋙ F) where
  toFun := Functor.whiskerLeft f
  invFun t := (Functor.Initial.extendCone.obj (⟨R, t⟩ : Cone (f ⋙ F))).π
  left_inv s := by
    apply NatTrans.ext
    funext i
    exact (show (⟨R, s⟩ : Cone F).π.app (f.obj (Functor.Initial.lift f i)) ≫
      F.map (Functor.Initial.homToLift f i) = _ from
        (⟨R, s⟩ : Cone F).w (Functor.Initial.homToLift f i))
  right_inv t := by
    apply NatTrans.ext
    funext i
    exact Functor.Initial.limit_cone_comp_aux (⟨R, t⟩ : Cone (f ⋙ F)) i

end

variable {C : Type*} [Category* C] [HasLimitsOfSize.{u, u + 1} C]
  [HasWeakSheafify (etaleTopology X) C] [HasWeakSheafify (etaleTopology (a ⋙ X)) C]
  (R : C) (F : Sheaf (etaleTopology X) C)

/-- Global sections are unchanged by restriction to a final diagram of levels. -/
def reindexSections [a.Final] :
    ((constantSheaf (etaleTopology X) C).obj R ⟶ F) ≃
      ((constantSheaf (etaleTopology (a ⋙ X)) C).obj R ⟶ (reindexSheaf X a C).obj F) :=
  ((sheafificationAdjunction (etaleTopology X) C).homEquiv _ F).trans
    ((sectionReindexEquiv (reindexOpen X a).op F.obj R).trans
      ((sheafificationAdjunction (etaleTopology (a ⋙ X)) C).homEquiv ((Functor.const _).obj R)
        ((reindexSheaf X a C).obj F)).symm)

/-- The equivalence is induced by the restriction functor itself. -/
theorem reindexSections_apply [a.Final] (g : (constantSheaf (etaleTopology X) C).obj R ⟶ F) :
    reindexSections X a R F g =
      (reindexConstant X a C R).hom ≫ (reindexSheaf X a C).map g := by
  apply ((sheafificationAdjunction (etaleTopology (a ⋙ X)) C).homEquiv _ _).injective
  unfold reindexSections
  erw [Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  change Functor.whiskerLeft (reindexOpen X a).op
    (toSheafify (etaleTopology X) ((Functor.const _).obj R) ≫ g.hom) =
      toSheafify (etaleTopology (a ⋙ X)) ((reindexOpen X a).op ⋙
        (Functor.const _).obj R) ≫
        (((reindexOpen X a).pushforwardContinuousSheafificationCompatibility C _ _).hom.app
          ((Functor.const _).obj R)).hom ≫ Functor.whiskerLeft (reindexOpen X a).op g.hom
  erw [← Category.assoc, Functor.toSheafify_pullbackSheafificationCompatibility]
  rfl

end EtaleHomotopy
