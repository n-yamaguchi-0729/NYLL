/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.EdgePro
public import Nyll.EtaleHomotopy.Pro.Extension.NaturalTransformation

/-!
# Pointed gauge classes on a pro-simplicial set

The filtered colimit of pointed gauge classes is contravariantly
functorial in the pointed pro-simplicial set and covariantly functorial
in the structure group. We record formulas on representatives for
both actions.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe w t u

namespace EtaleHomotopy

namespace EdgeCocycle

/-- Pullback of gauge classes on pointed simplicial sets. -/
def classFunctor (G : Type u) [Group G] :
    (Under (SSet.stdSimplex.{u}.obj ⦋0⦌))ᵒᵖ ⥤ Type u where
  obj X := Classes G (baseVertex X.unop)
  map f := TypeCat.ofHom (pullbackClass f.unop.right (map_baseVertex f.unop))
  map_id X := by
    refine ConcreteCategory.hom_ext _ _ fun a ↦ ?_
    obtain ⟨c, rfl⟩ := Quotient.exists_rep a
    rfl
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun a ↦ ?_
    obtain ⟨c, rfl⟩ := Quotient.exists_rep a
    rfl

/-- Change of group on pointed gauge classes is natural. -/
def classMap {G H : Type u} [Group G] [Group H] (φ : G →* H) :
    classFunctor G ⟶ classFunctor H where
  app X := TypeCat.ofHom (mapClass (x := baseVertex X.unop) φ)
  naturality X Y f := by
    refine ConcreteCategory.hom_ext _ _ fun a ↦ ?_
    obtain ⟨c, rfl⟩ := Quotient.exists_rep (s := gaugeSetoid G (baseVertex X.unop)) a
    rfl

end EdgeCocycle

namespace ProSSet

open EdgeCocycle

/-- Pointed edge cocycles modulo gauge and common refinement. -/
def edgeClasses (G : Type u) [Group G] :
    (Pro.{w, t} (Under (SSet.stdSimplex.{u}.obj ⦋0⦌)))ᵒᵖ ⥤ Type (max w u) :=
  Pro.extend (classFunctor G ⋙ uliftFunctor.{w})

variable {G H : Type u} [Group G] [Group H]
  (P : Pro.{w, t} (Under (SSet.stdSimplex.{u}.obj ⦋0⦌)))

/-- The class of a cocycle given at a single stage. -/
def edgeClassAt (i : P.I) (c : EdgeCocycle G (P.diagram.obj i).right) :
    (edgeClasses G).obj (op P) :=
  Pro.extendι (classFunctor G ⋙ uliftFunctor.{w}) P i
    (ULift.up (c.toClass (baseVertex (P.diagram.obj i))))

/-- Every pro-class comes from one stage. -/
theorem exists_edgeClassAt (x : (edgeClasses G).obj (op P)) :
    ∃ i c, edgeClassAt P i c = x := by
  let D := P.diagram.op ⋙ classFunctor G ⋙ uliftFunctor.{w}
  obtain ⟨j, y, h⟩ := Types.jointly_surjective D (colimit.isColimit _) x
  obtain ⟨c, e⟩ := Quotient.exists_rep
    (s := gaugeSetoid G (baseVertex (P.diagram.obj j.unop))) y.down
  exact ⟨j.unop, c, (congrArg (fun z ↦ colimit.ι D j (ULift.up z)) e).trans h⟩

/-- Change the structure group of a pointed pro-class. -/
def edgeClassesMap (φ : G →* H) : edgeClasses.{w, t} G ⟶ edgeClasses H :=
  Pro.extendNatTrans (Functor.whiskerRight (classMap φ) uliftFunctor.{w})

/-- Changing the group is computed on any representative. -/
theorem edgeClassesMap_apply (φ : G →* H) (i : P.I)
    (c : EdgeCocycle G (P.diagram.obj i).right) :
    (edgeClassesMap φ).app (op P) (edgeClassAt P i c) = edgeClassAt P i (c.map φ) :=
  congrArg (fun g : ULift.{w} (Classes G (baseVertex (P.diagram.obj i))) ⟶
    (edgeClasses H).obj (op P) ↦ g (ULift.up (c.toClass (baseVertex (P.diagram.obj i)))))
    (Pro.extendι_extendNatTrans (Functor.whiskerRight (classMap φ) uliftFunctor.{w}) P i)

/-- Pullback of a class represented at stage `j` uses any stage representative
of the corresponding component of the pro-morphism. -/
theorem edgeClasses_map_stage {Q : Pro.{w, t} (Under (SSet.stdSimplex.{u}.obj ⦋0⦌))}
    (f : P ⟶ Q) {i : P.I} {j : Q.I} {a : P.diagram.obj i ⟶ Q.diagram.obj j}
    (h : P.stage i a = f.app j) (c : EdgeCocycle G (Q.diagram.obj j).right) :
    (edgeClasses G).map f.op (edgeClassAt Q j c) = edgeClassAt P i (c.pullback a.right) := by
  let F := classFunctor G ⋙ uliftFunctor.{w}
  exact congrArg (fun g : F.obj (op (Q.diagram.obj j)) ⟶ Pro.extendObj F P ↦
    g (ULift.up (c.toClass (baseVertex (Q.diagram.obj j)))))
    ((Pro.extendι_map F f j).trans (congrArg (Pro.extendClass F P) h.symm))

end ProSSet

end EtaleHomotopy
