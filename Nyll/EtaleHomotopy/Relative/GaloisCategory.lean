/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.FixedHomotopy
public import Nyll.EtaleHomotopy.Relative.GaloisSystem

/-!
# Relative hypercovers over the Galois coverings of a connected target

Friedlander (1973), Corollary 1.5. The strict category is connected and
codirected, its homotopy category is cofiltered, and both are fibered
over the pointed Galois index. Their fibers are described by fixing the
Čech nerve of the specified cover throughout.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {X Y : Scheme.{u}} [ConnectedSpace Y] (x : GeometricPoint X) (f : X ⟶ Y)

/-- The diagram of Čech nerves with target marked by the image of x. -/
abbrev galoisTargets : PointedGaloisCover (x.map f) ⥤ SpecialHypercover (x.hom ≫ f) :=
  PointedGaloisCover.diagram (x.map f)

/-- Relative hypercovers with pointed Galois Čech target. -/
abbrev GaloisRelativeHypercover := RelativeSystem (galoisTargets x f)

/-- The homotopy category with pointed Galois Čech targets. -/
abbrev GaloisRelativeHR := RelativeSystemHR (galoisTargets x f)

namespace GaloisRelativeHypercover

/-- Projection to the category ET/Y of pointed Galois covers. -/
abbrev projection : GaloisRelativeHypercover x f ⥤ PointedGaloisCover (x.map f) :=
  RelativeSystem.projection (galoisTargets x f)

theorem connected : CategoryTheory.IsConnected (GaloisRelativeHypercover x f) := inferInstance

theorem codirected {U V W : GaloisRelativeHypercover x f} (a : U ⟶ W) (b : V ⟶ W) :
    ∃ (R : GaloisRelativeHypercover x f) (p : R ⟶ U) (q : R ⟶ V), p ≫ a = q ≫ b :=
  RelativeSystem.codirected a b

theorem isFibered : (projection x f).IsFibered := inferInstance

/-- The fiber over a pointed Galois cover is the category with target
fixed to be its Čech nerve. -/
def fiberEquivalence (A : PointedGaloisCover (x.map f)) :
    FixedRelative ((galoisTargets x f).obj A) ≌ (projection x f).Fiber A :=
  RelativeSystem.fiberEquivalence (galoisTargets x f) A

end GaloisRelativeHypercover

namespace GaloisRelativeHR

/-- Projection from the homotopy category to ET/Y. -/
abbrev projection : GaloisRelativeHR x f ⥤ PointedGaloisCover (x.map f) :=
  RelativeSystemHR.projection (galoisTargets x f)

theorem cofiltered : IsCofiltered (GaloisRelativeHR x f) := inferInstance

theorem isFibered : (projection x f).IsFibered := inferInstance

/-- On the homotopy category each fiber is the fixed-target homotopy
category for the corresponding Čech nerve. -/
def fiberEquivalence (A : PointedGaloisCover (x.map f)) :
    FixedRelativeHR ((galoisTargets x f).obj A) ≌ (projection x f).Fiber A :=
  RelativeSystemHR.fiberEquivalence (galoisTargets x f) A

end GaloisRelativeHR

end EtaleHomotopy
