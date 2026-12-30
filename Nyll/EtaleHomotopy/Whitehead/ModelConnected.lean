/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Completion.Forget
public import Nyll.EtaleHomotopy.Pro.Homotopy.Components
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.HomotopySlice

/-!
# Connectedness of concrete models

The component functor on the localization detects preconnectedness,
so it is possible to transport this property along arbitrary isomorphisms
of pointed homotopy types.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace EtaleHomotopy.Whitehead

/-- Compute components of the underlying space of a pointed homotopy type. -/
def componentsIso (X : PointedSSet.{u}) :
    (forgetHoPointedSSet ⋙ homotopyπ₀).obj (pointedHomotopyType.obj X) ≅ X.right.π₀ :=
  homotopyπ₀.mapIso (forgetHoPointedSSetIso.app X) ≪≫ homotopyπ₀Iso.app X.right

theorem isPreconnected_of_iso {X Y : PointedSSet.{u}} [X.right.IsPreconnected]
    (e : pointedHomotopyType.obj X ≅ pointedHomotopyType.obj Y) :
    Y.right.IsPreconnected := by
  let a : X.right.π₀ ≅ Y.right.π₀ := (componentsIso X).symm ≪≫
    (forgetHoPointedSSet ⋙ homotopyπ₀).mapIso e ≪≫ componentsIso Y
  exact a.toEquiv.symm.injective.subsingleton

theorem isPreconnected_model {T : ConnectedHoPointedSSet.{u}} {Y : PointedSSet.{u}}
    (e : T.obj ≅ pointedHomotopyType.obj Y) : Y.right.IsPreconnected := by
  obtain ⟨X, h, d⟩ := T.property
  exact isPreconnected_of_iso (X := X) (eqToIso d ≪≫ e)

end EtaleHomotopy.Whitehead
