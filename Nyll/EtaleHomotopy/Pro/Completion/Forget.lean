/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Completion.WeakEquivalence
public import Nyll.EtaleHomotopy.Pro.NaturalTransformation

/-!
# Forgetting the marked vertex after localization

The forgetful functor on pointed simplicial sets preserves weak
equivalences by definition. It descends to the localized categories,
also levelwise for pro-objects of arbitrary index size.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Simplicial

universe w v u

namespace EtaleHomotopy

/-- Forget the marked vertex before localization. -/
abbrev forgetPointedSSet : PointedSSet.{u} ⥤ SSet.{u} := Under.forget _

/-- The unpointed homotopy type inverts pointed weak equivalences. -/
theorem forgetPointedSSet_inverts :
    pointedWeakEquivalences.{u}.IsInvertedBy (forgetPointedSSet ⋙ simplicialHomotopyType) :=
  fun _ _ f hf ↦ isIso_simplicialHomotopyType_map (f := f.right) hf

/-- Forget the marked vertex in the homotopy category. -/
def forgetHoPointedSSet : HoPointedSSet.{u} ⥤ HoSSet.{u} :=
  Localization.lift _ forgetPointedSSet_inverts pointedHomotopyType

/-- Forgetting the point commutes with passage to the homotopy category. -/
def forgetHoPointedSSetIso :
    pointedHomotopyType.{u} ⋙ forgetHoPointedSSet ≅ forgetPointedSSet ⋙ simplicialHomotopyType :=
  Localization.fac _ forgetPointedSSet_inverts _

/-- The same compatibility for pointed pro-simplicial sets. -/
def forgetProHoPointedSSetIso :
    toProHoPointedSSet.{w, v, u} ⋙ Pro.map forgetHoPointedSSet ≅
      Pro.map forgetPointedSSet ⋙ Pro.map simplicialHomotopyType := by
  unfold toProHoPointedSSet
  rw [← Pro.map_comp, ← Pro.map_comp]
  exact Pro.mapNatIso forgetHoPointedSSetIso

end EtaleHomotopy
