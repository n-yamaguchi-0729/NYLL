/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Category

/-!
# The fully faithful contravariant functor of points

A pro-object represents a functor on the original category, assigning to
a test object the set of maps to its constant system. Natural
transformations of these functors are precisely pro-morphisms in the
opposite direction.
-/

@[expose] public section

open CategoryTheory

universe w t w' t' w'' t'' v u

namespace EtaleHomotopy.Pro

variable {C : Type u} [Category.{v} C]

variable {X Y : Pro.{w, t} C}

/-- The natural transformation of functors of points given by pullback. -/
def Hom.natTrans (f : X.Hom Y) : Y.toFunctor ⟶ X.toFunctor where
  app _ := TypeCat.ofHom f.pull
  naturality {_ _} a := ConcreteCategory.hom_ext _ _ (f.pull_post a)

/-- A transformation of functors of points determines a pro-morphism by
evaluation on the universal maps to individual stages. -/
def homOfNatTrans (α : Y.toFunctor ⟶ X.toFunctor) : X.Hom Y where
  app j := α.app _ (Y.stage j (𝟙 _))
  naturality {j k} a := by
    refine (α.naturality_apply (Y.diagram.map a) (Y.stage j (𝟙 _))).symm.trans ?_
    exact congrArg (fun x ↦ α.app (Y.diagram.obj k) x) ((Hom.id Y).naturality a)

/-- The contravariant Yoneda description of pro-morphisms. -/
def homEquivNatTrans (X Y : Pro.{w, t} C) :
    (X ⟶ Y) ≃ (Y.toFunctor ⟶ X.toFunctor) where
  toFun := Hom.natTrans
  invFun := homOfNatTrans
  left_inv f := Hom.ext fun j ↦ X.post_id (f.app j)
  right_inv α := by
    refine NatTrans.ext (funext fun T ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    obtain ⟨j, a, rfl⟩ := Y.exists_stage x
    refine (α.naturality_apply a (Y.stage j (𝟙 _))).symm.trans ?_
    exact congrArg (fun x ↦ α.app T x) (congrArg (Y.stage j) (Category.id_comp a))

/-- The functor of points embeds the opposite of the pro-category into
the functor category on the original category. -/
def coyoneda (C : Type u) [Category.{v} C] :
    (Pro.{w, t} C)ᵒᵖ ⥤ C ⥤ Type (max w v) where
  obj X := X.unop.toFunctor
  map f := Hom.natTrans f.unop
  map_id _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ Hom.id_pull)
  map_comp f g := NatTrans.ext (funext fun _ ↦
    ConcreteCategory.hom_ext _ _ (Hom.comp_pull g.unop f.unop))

/-- The functor of points is fully faithful. -/
def coyonedaFullyFaithful (C : Type u) [Category.{v} C] :
    (coyoneda.{w, t} C).FullyFaithful where
  preimage {X Y} α := ((homEquivNatTrans Y.unop X.unop).symm α).op
  map_preimage {X Y} α := (homEquivNatTrans Y.unop X.unop).apply_symm_apply α
  preimage_map {X Y} f := Quiver.Hom.unop_inj
    ((homEquivNatTrans Y.unop X.unop).symm_apply_apply f.unop)

instance : (coyoneda.{w, t} C).Full := (coyonedaFullyFaithful C).full
instance : (coyoneda.{w, t} C).Faithful := (coyonedaFullyFaithful C).faithful

/-- To test a pro-isomorphism it suffices to test pullback on the colimit
of maps to each fixed object. -/
theorem isIso_of_pull_bijective (f : X ⟶ Y) (h : ∀ T : C,
    Function.Bijective (f.pull : Y.To T → X.To T)) : IsIso f := by
  have : ∀ T, IsIso (((coyoneda C).map f.op).app T) :=
    fun T ↦ (isIso_iff_bijective _).mpr (h T)
  have := NatIso.isIso_of_isIso_app ((coyoneda C).map f.op)
  have := (coyonedaFullyFaithful C).isIso_of_isIso_map f.op
  exact isIso_of_op f

end EtaleHomotopy.Pro
