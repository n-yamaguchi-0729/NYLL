/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Reflection.Index

/-!
# Universal property of the pro-completion

The projection from the category of elements is a pro-object. A
class with target `F(T)` specifies a stage and hence a projection to
`T`. This is the inverse to precomposition with the universal map.
The result extends to inverse systems of targets of any index size.
-/

@[expose] public section

open CategoryTheory

universe w t w' t' v u v' u'

namespace EtaleHomotopy.Pro.Reflection

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  (F : D ⥤ C) [∀ S : C, IsCofiltered (StructuredArrow S F)] (X : Pro.{w, t} C)

/-- The inverse system of all targets of maps from `X`. -/
def obj : Pro.{max w v u', v'} D :=
  Pro.of (Functor.Elements.π (F ⋙ X.toFunctor))

/-- The compatible family of maps that index the completed system. -/
def unit : X.Hom (mapObj F (obj F X)) where
  app i := i.val
  naturality a := a.map_val

/-- Regard a map out of `X` as the projection to its own stage. -/
def project {T : D} (x : X.To (F.obj T)) : (obj F X).To T :=
  (obj F X).stage ((F ⋙ X.toFunctor).elementsMk T x) (𝟙 T)

/-- Maps from the completed system to an ordinary target recover the original functor. -/
def toEquiv (T : D) : (obj F X).To T ≃ X.To (F.obj T) where
  toFun x := (unit F X).pull (mapTo F _ x)
  invFun := project F X
  left_inv y := by
    obtain ⟨p, f, rfl⟩ := (obj F X).exists_stage y
    let q := (F ⋙ X.toFunctor).elementsMk T (X.post (F.map f) p.val)
    let a : p ⟶ q := ⟨f, rfl⟩
    exact ((obj F X).stage_refine a (𝟙 T)).symm.trans
      (congrArg ((obj F X).stage p) (Category.comp_id f))
  right_inv x := by
    change X.post (F.map (𝟙 T)) x = x
    rw [F.map_id, post_id]

theorem toEquiv_stage (T : D) (p : Index F X) (f : p.obj ⟶ T) :
    toEquiv F X T ((obj F X).stage p f) = X.post (F.map f) p.val := rfl

theorem toEquiv_post {T U : D} (f : T ⟶ U) (x : (obj F X).To T) :
    toEquiv F X U ((obj F X).post f x) = X.post (F.map f) (toEquiv F X T x) := by
  change (unit F X).pull (mapTo F _ _) = _
  rw [mapTo_post, Hom.pull_post]
  rfl

variable (Y : Pro.{w', t'} D)

/-- The unique factorization through the universal map into the completion. -/
def lift (g : X.Hom (mapObj F Y)) : (obj F X).Hom Y where
  app j := (toEquiv F X (Y.diagram.obj j)).symm (g.app j)
  naturality a := by
    apply (toEquiv F X _).injective
    erw [toEquiv_post, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact g.naturality a

/-- The completion adjunction, allowing different source and target index sizes. -/
def homEquiv : (obj F X).Hom Y ≃ X.Hom (mapObj F Y) where
  toFun f := (unit F X).comp (mapHom F f)
  invFun := lift F X Y
  left_inv f := Hom.ext fun j ↦ (toEquiv F X _).symm_apply_apply (f.app j)
  right_inv g := Hom.ext fun j ↦ (toEquiv F X _).apply_symm_apply (g.app j)

theorem homEquiv_app (f : (obj F X).Hom Y) (j : Y.I) :
    (homEquiv F X Y f).app j = toEquiv F X (Y.diagram.obj j) (f.app j) := rfl

end EtaleHomotopy.Pro.Reflection
