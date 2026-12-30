/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Quasicoherent.QuasicoherentLocal
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
import StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Colimits

/-!
# Quasicoherence of actual binary coproducts

Quasicoherent modules are closed under colimits. The binary case uses the
diagram formed by the two modules, and an equivalence transports it to native
sheaves of modules.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Modules

/-- Actual binary coproducts of quasicoherent modules are quasicoherent on an affine scheme. -/
theorem isQuasicoherent_coprod_toSpec {R : CommRingCat.{u}}
    (M N : (Spec R).Modules) [M.IsQuasicoherent] [N.IsQuasicoherent] :
    (M ⨿ N).IsQuasicoherent := by
  refine Stacks.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_colimit (pair M N) ?_
  rintro ⟨_ | _⟩
  · exact ‹M.IsQuasicoherent›
  · exact ‹N.IsQuasicoherent›

/-- The actual binary coproduct of quasicoherent scheme modules is quasicoherent. -/
theorem isQuasicoherent_coprod {X : Scheme.{u}}
    (M N : X.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent] :
    (M ⨿ N).IsQuasicoherent := by
  refine Stacks.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_colimit (pair M N) ?_
  rintro ⟨_ | _⟩
  · exact ‹M.IsQuasicoherent›
  · exact ‹N.IsQuasicoherent›

end AlgebraicGeometry.Scheme.Modules

namespace SheafOfModules

/-- The actual native binary coproduct of quasicoherent sheaves on a scheme is quasicoherent. -/
theorem isQuasicoherent_coprod_native {X : AlgebraicGeometry.Scheme.{u}}
    (M N : SheafOfModules.{u} X.ringCatSheaf) [M.IsQuasicoherent] [N.IsQuasicoherent] :
    (M ⨿ N).IsQuasicoherent := by
  let E : X.Modules ≌ SheafOfModules.{u} X.ringCatSheaf :=
    AlgebraicGeometry.Scheme.Modules.sheafOfModulesEquivalence X
  have : (E.inverse.obj M).IsQuasicoherent := inferInstanceAs M.IsQuasicoherent
  have : (E.inverse.obj N).IsQuasicoherent := inferInstanceAs N.IsQuasicoherent
  have h : (E.inverse.obj M ⨿ E.inverse.obj N).IsQuasicoherent :=
    AlgebraicGeometry.Scheme.Modules.isQuasicoherent_coprod
      (E.inverse.obj M) (E.inverse.obj N)
  let e : E.functor.obj (E.inverse.obj M ⨿ E.inverse.obj N) ≅ M ⨿ N :=
    (PreservesColimitPair.iso E.functor (E.inverse.obj M) (E.inverse.obj N)).symm
  exact (isQuasicoherent X.ringCatSheaf).prop_of_iso e h

end SheafOfModules
