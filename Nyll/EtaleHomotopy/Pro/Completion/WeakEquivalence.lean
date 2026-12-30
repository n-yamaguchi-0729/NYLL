/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Completion.Derived
public import Nyll.EtaleHomotopy.Pro.Completion.ProNaturality

/-!
# Weak equivalences of pointed pro-homotopy types

Friedlander, Definition 6.1. The functor denoted by `#` applies the
positive derived coskeleton tower to every index of a pro-object. A
weak equivalence is a map which becomes invertible after this operation.

The product-index construction commutes with localization up to a
specified natural isomorphism. Thus on a pro-simplicial set one may
compute with the explicit coskeleta of singular realizations, without
choosing representatives in the localized category.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe w t u

namespace EtaleHomotopy

/-- Stagewise localization of pointed pro-simplicial sets. -/
def toProHoPointedSSet :
    Pro.{w, t} PointedSSet.{u} ⥤ Pro.{w, t} HoPointedSSet.{u} :=
  Pro.map pointedHomotopyType

namespace Coskeleton

/-- The derived coskeleton tower on a pointed pro-simplicial set before localization. -/
def proDerived : Pro.{w, t} PointedSSet.{u} ⥤ Pro.{w, t} PointedSSet.{u} :=
  Pro.Tower.extend derived

/-- The endofunctor `#` of pointed pro-homotopy types. -/
def sharp : Pro.{w, t} HoPointedSSet.{u} ⥤ Pro.{w, t} HoPointedSSet.{u} :=
  Pro.Tower.extend onHomotopy

/-- The concrete product diagram at the pair consisting of degree `k`
and original index `i`. -/
theorem proDerived_obj (X : Pro.{w, t} PointedSSet.{u}) (k : ℕ) (i : X.I) :
    ((proDerived.obj X).diagram.obj (op k, i)).right =
      (SSet.cosk (k + 1)).obj
        (TopCat.toSSet.obj (SSet.toTop.obj (X.diagram.obj i).right)) := rfl

/-- The product index computes the derived tower in each homotopy type. -/
theorem sharp_obj (X : Pro.{w, t} HoPointedSSet.{u}) (k : ℕᵒᵖ) (i : X.I) :
    (sharp.obj X).diagram.obj (k, i) = (onHomotopy.obj (X.diagram.obj i)).obj k := rfl

/-- Compute a component of the image of an arbitrary pro-morphism from
a representative at one stage. -/
theorem sharp_map_app {X Y : Pro.{w, t} HoPointedSSet.{u}} (f : X ⟶ Y)
    {i : X.I} {j : Y.I} {a : X.diagram.obj i ⟶ Y.diagram.obj j}
    (ha : X.stage i a = f.app j) (k : ℕᵒᵖ) :
    (sharp.map f).app (k, j) =
      (sharp.obj X).stage (k, i) ((onHomotopy.map a).app k) :=
  congrArg (Pro.Tower.applyTo onHomotopy X k) ha.symm

/-- The product tower of concrete derived coskeleta computes `#`
after passing to pointed homotopy types. -/
def sharpIso :
    toProHoPointedSSet.{w, t, u} ⋙ sharp ≅ proDerived ⋙ toProHoPointedSSet := by
  unfold toProHoPointedSSet sharp proDerived
  rw [← Pro.Tower.extend_pre]
  exact Pro.Tower.extensionFunctor.mapIso onHomotopyIso ≪≫
    Pro.Tower.extendPost derived pointedHomotopyType

end Coskeleton

/-- Weak equivalences in the pointed pro-homotopy category. -/
def proWeakEquivalences : MorphismProperty (Pro.{w, t} HoPointedSSet.{u}) :=
  (MorphismProperty.isomorphisms _).inverseImage Coskeleton.sharp

instance : proWeakEquivalences.{w, t, u}.IsMultiplicative :=
  inferInstanceAs (((MorphismProperty.isomorphisms _).inverseImage
    Coskeleton.sharp.{w, t, u}).IsMultiplicative)

instance : proWeakEquivalences.{w, t, u}.HasTwoOutOfThreeProperty :=
  inferInstanceAs (((MorphismProperty.isomorphisms _).inverseImage
    Coskeleton.sharp.{w, t, u}).HasTwoOutOfThreeProperty)

/-- The defining test for a weak equivalence on pro-homotopy types. -/
theorem proWeakEquivalences_iff {X Y : Pro.{w, t} HoPointedSSet.{u}} (f : X ⟶ Y) :
    proWeakEquivalences f ↔ IsIso (Coskeleton.sharp.map f) := Iff.rfl

/-- A morphism of pointed pro-simplicial sets induces a weak equivalence
if and only if its concrete derived tower becomes invertible after localization. -/
theorem proWeakEquivalences_map_iff {X Y : Pro.{w, t} PointedSSet.{u}} (f : X ⟶ Y) :
    proWeakEquivalences (toProHoPointedSSet.map f) ↔
      IsIso (toProHoPointedSSet.map (Coskeleton.proDerived.map f)) :=
  NatIso.isIso_map_iff Coskeleton.sharpIso f

end EtaleHomotopy
