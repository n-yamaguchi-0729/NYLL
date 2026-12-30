/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Iso
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Invertible.Rigidify
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Schemes.RigidifiedLineBundleOfInvertible

public import Nyll.SchemeTheory.CategoryTheory.MonoidalCategoryIsoTensorIsoTensorUnit

/-! # Pulling back an invertible module twice -/

@[expose] public section

open CategoryTheory MonoidalCategory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

namespace IsInvertible

theorem nonempty_iso_pullback_pullback_of_rigidify_iso_unit
    {T P : Scheme.{u}} (σ : T ⟶ P) (q : P ⟶ T) {L : P.Modules} (hL : Scheme.Modules.IsInvertible L)
    (e : Nonempty (Scheme.Modules.rigidify σ q L ≅ SheafOfModules.unit P.ringCatSheaf)) :
    Nonempty (L ≅ (Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback σ).obj L)) := by
  let D := (Modules.pullback q).obj (Modules.tensorDual ((Modules.pullback σ).obj L))
  apply nonempty_iso_of_tensor_iso_tensorUnit (Iso.refl D)
  · exact e.map fun trivialization => β_ _ _ ≪≫ trivialization
  · exact (hL.pullback σ).dual.2.map fun ev =>
      β_ _ _ ≪≫ (pullbackTensorObjIso q _ _).symm ≪≫
        (Modules.pullback q).mapIso ev ≪≫ pullbackUnitIso q

end IsInvertible

end AlgebraicGeometry.Scheme.Modules
