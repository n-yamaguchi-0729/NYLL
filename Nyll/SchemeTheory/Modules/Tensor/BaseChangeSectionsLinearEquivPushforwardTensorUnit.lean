/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
import StacksFrontier.AlgebraicGeometry.AffinePushforward.Basic
import StacksFrontier.AlgebraicGeometry.CoherentOfFiniteType.Basis
import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentBaseChange

/-! # Restriction of affine direct images

Use quasicoherence of the direct image to extend scalars along the
restriction map on the base. The formula on pure tensors specializes
to restriction of functions for the unit module.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory TensorProduct
open Stacks.AlgebraicGeometry.QuasicoherentBaseChange

namespace AlgebraicGeometry.Scheme.Modules

theorem affinePushforward_tmul {X Y : Scheme.{u}} (π : Y ⟶ X) [IsAffineHom π]
    (M : Y.Modules) [M.IsQuasicoherent] {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    let : Algebra Γ(X, U) Γ(X, V) := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
    ∃ e : Γ(X, V) ⊗[Γ(X, U)] Γ((pushforward π).obj M, U) ≃ₗ[Γ(X, V)]
        Γ((pushforward π).obj M, V),
      ∀ (r : Γ(X, V)) (m : Γ((pushforward π).obj M, U)),
        e (r ⊗ₜ[Γ(X, U)] m) = r • ((pushforward π).obj M).presheaf.map (homOfLE h).op m := by
  let P := (pushforward π).obj M
  have : P.IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom π M
  let := algebraOfLE X h
  refine ⟨baseChangeEquiv P hV hU h, fun r m => ?_⟩
  have eq := (baseChangeEquiv P hV hU h).map_smul r ((1 : Γ(X, V)) ⊗ₜ[Γ(X, U)] m)
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, baseChangeEquiv_one_tmul] at eq
  exact eq

theorem exists_baseChange_sections_linearEquiv_pushforward_tensorUnit_of_affineOpen_le
    {X Y : Scheme.{u}} (π : Y ⟶ X) [IsAffineHom π]
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ U) :
    let : Algebra Γ(X, U) Γ(X, V) := (X.presheaf.map (homOfLE hVU).op).hom.toAlgebra
    ∃ e : Γ(X, V) ⊗[Γ(X, U)] Γ((Scheme.Modules.pushforward π).obj (𝟙_ Y.Modules), U) ≃ₗ[Γ(X, V)]
        Γ((Scheme.Modules.pushforward π).obj (𝟙_ Y.Modules), V),
      ∀ m : Γ((Scheme.Modules.pushforward π).obj (𝟙_ Y.Modules), U),
        e ((1 : Γ(X, V)) ⊗ₜ[Γ(X, U)] m) =
          ((Scheme.Modules.pushforward π).obj (𝟙_ Y.Modules)).presheaf.map (homOfLE hVU).op m := by
  have : (𝟙_ Y.Modules).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isQuasicoherent_unit (R := Y.ringCatSheaf)
  let := (X.presheaf.map (homOfLE hVU).op).hom.toAlgebra
  obtain ⟨e, he⟩ := affinePushforward_tmul π (𝟙_ Y.Modules) hU hV hVU
  exact ⟨e, fun m => (he 1 m).trans (one_smul Γ(X, V) _)⟩

end AlgebraicGeometry.Scheme.Modules
