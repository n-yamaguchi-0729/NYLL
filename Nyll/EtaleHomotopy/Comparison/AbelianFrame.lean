/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.ConstantSheaf
public import Nyll.EtaleHomotopy.Comparison.Frame
public import Nyll.EtaleHomotopy.Comparison.Lift
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import StacksFrontier.CategoryTheory.Sites.LocallyConstant.Defs

/-!
# Trivializing an abelian sheaf over a slice

The constant sheaf over the site localized at an étale open is the
restriction of the sheaf of component functions. Thus the ordinary
isomorphism of sheaves on the localized site supplies evaluations
and product cones on every test object.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy

open Comparison

variable {X : SimplicialObject Scheme.{u}} [LocallyNoetherianLevels X]
  {F : AbelianSheaf X} {A : Ab.{u + 1}}

/-- Restrict the description by component functions to an étale slice. -/
def overComponentIso (W : EtaleOpen X) :
    constantSheaf ((etaleTopology X).over W) Ab.{u + 1} ≅
      componentSheafFunctor X ⋙ (etaleTopology X).overPullback Ab.{u + 1} W :=
  Functor.isoWhiskerLeft (Functor.const (EtaleOpen X)ᵒᵖ)
      ((Over.forget W).pushforwardContinuousSheafificationCompatibility
        Ab.{u + 1} ((etaleTopology X).over W) (etaleTopology X)) ≪≫
    Functor.isoWhiskerRight (constantSheafComponentsIso X)
      ((etaleTopology X).overPullback Ab.{u + 1} W)

variable {W : EtaleOpen X}

namespace EtaleFrame

/-- An isomorphism of restrictions to the slice gives a frame. -/
def ofComponentIso
    (t : ((etaleTopology X).overPullback Ab.{u + 1} W).obj F ≅
      ((etaleTopology X).overPullback Ab.{u + 1} W).obj ((componentSheafFunctor X).obj A)) :
    EtaleFrame F.obj W A where
  eval p x := t.hom.hom.app (op (Over.mk p)) ≫ functionEval (fun _ ↦ A) x
  isLimit {V} p := by
    let a := ((sheafToPresheaf _ _).mapIso t).app (op (Over.mk p))
    refine IsLimit.ofIsoLimit (functionFanIsLimit (fun _ : ConnectedComponents V.left ↦ A))
      (Cone.ext a.symm ?_)
    intro i
    exact (a.inv_hom_id_assoc (functionEval (fun _ ↦ A) i.as)).symm
  naturality {T V} g p x := by
    let a : Over.mk (g ≫ p) ⟶ Over.mk p := Over.homMk g
    exact t.hom.hom.naturality_assoc a.op (functionEval (fun _ ↦ A) x)

/-- Construct a frame from an ordinary trivialization of the sheaf over the localized site. -/
def ofAbelianTrivialization
    (t : ((etaleTopology X).overPullback Ab.{u + 1} W).obj F ≅
      (constantSheaf ((etaleTopology X).over W) Ab.{u + 1}).obj A) :
    EtaleFrame F.obj W A :=
  ofComponentIso (t ≪≫ (overComponentIso W).app A)

/-- Recover the usual trivialization of an abelian sheaf from a frame. -/
def abelianTrivialization (e : EtaleFrame F.obj W A) :
    ((etaleTopology X).overPullback Ab.{u + 1} W).obj F ≅
      (constantSheaf ((etaleTopology X).over W) Ab.{u + 1}).obj A := by
  let G := ((etaleTopology X).overPullback Ab.{u + 1} W).obj F
  let H := ((etaleTopology X).overPullback Ab.{u + 1} W).obj ((componentSheafFunctor X).obj A)
  let a (V : (Over W)ᵒᵖ) : G.obj.obj V ≅ H.obj.obj V :=
    (e.isLimit V.unop.hom).conePointUniqueUpToIso
      (functionFanIsLimit (fun _ : ConnectedComponents V.unop.left.left ↦ A))
  have ha (V : (Over W)ᵒᵖ) (x : ConnectedComponents V.unop.left.left) :
      (a V).hom ≫ functionEval (fun _ ↦ A) x = e.eval V.unop.hom x :=
    (e.isLimit V.unop.hom).conePointUniqueUpToIso_hom_comp
      (functionFanIsLimit (fun _ ↦ A)) (Discrete.mk x)
  let b : G.obj ≅ H.obj := NatIso.ofComponents a (by
    intro V T g
    refine Fan.IsLimit.hom_ext
      (functionFanIsLimit (fun _ : ConnectedComponents T.unop.left.left ↦ A)) _ _ fun x ↦ ?_
    let y : ConnectedComponents V.unop.left.left := schemeComponents.map g.unop.left.left x
    have h : H.obj.map g ≫ functionEval (fun _ ↦ A) x = functionEval (fun _ ↦ A) y := rfl
    erw [Category.assoc, Category.assoc, h, ha, ha]
    have hn := e.naturality g.unop.left V.unop.hom x
    rw [Over.w g.unop] at hn
    exact hn)
  exact (sheafToPresheaf _ _).preimageIso (X := G) (Y := H) b ≪≫
    ((overComponentIso W).app A).symm

end EtaleFrame

end EtaleHomotopy
