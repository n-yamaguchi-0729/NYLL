/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Restrict
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor

public import StacksFrontier.AlgebraicGeometry.Descent.FlatBaseChange

/-! # Pullbacks of the unit on inverse images -/

@[expose] public section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- A chosen model pulls back to a chosen model on the inverse image. -/
noncomputable def preimageUnitModel {X Y : Scheme.{u}} (g : Y ⟶ X) {L : X.Modules}
    {U : X.Opens} (e : (pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    (pullback (g ⁻¹ᵁ U).ι).obj ((pullback g).obj L) ≅
      SheafOfModules.unit (g ⁻¹ᵁ U).toScheme.ringCatSheaf :=
  (Stacks.Modules.pullbackSquareIso U.ι (g ⁻¹ᵁ U).ι g (g ∣_ U)
    (morphismRestrict_ι g U)).app L ≪≫
    (pullback (g ∣_ U)).mapIso e ≪≫ pullbackUnitIso (g ∣_ U)

theorem nonempty_pullback_preimage_iso_unit_of_pullback_iso_unit
    {X Y : Scheme.{u}} (g : Y ⟶ X) {L : X.Modules} {U : X.Opens}
    (e : (pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    Nonempty ((pullback (g ⁻¹ᵁ U).ι).obj ((pullback g).obj L) ≅
      SheafOfModules.unit (g ⁻¹ᵁ U).toScheme.ringCatSheaf) :=
  ⟨preimageUnitModel g e⟩

end AlgebraicGeometry.Scheme.Modules
