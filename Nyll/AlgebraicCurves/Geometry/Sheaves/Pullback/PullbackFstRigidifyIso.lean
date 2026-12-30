/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleIsoTensorUnitLocalRing
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Invertible.Rigidify
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Invertible.InvertibleRigidify

/-! # Rigidification along the first projection -/

@[expose] public section

open CategoryTheory MonoidalCategory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

theorem rigidify_local_fibre {T P : Scheme.{u}} (σ : T ⟶ P) (q : P ⟶ T)
    (L : P.Modules) (hL : IsInvertible L)
    {A : Type u} [CommRing A] [IsLocalRing A] (x : Spec (.of A) ⟶ T) :
    Nonempty ((pullback (Limits.pullback.fst q x)).obj (rigidify σ q L) ≅
      (pullback (Limits.pullback.fst q x)).obj L) := by
  have line := ((hL.pullback σ).dual.1).pullback x
  refine line.nonempty_iso_tensorUnit_of_isLocalRing.map fun e => ?_
  let t := Limits.pullback.snd q x
  exact baseTwistIso (Limits.pullback.condition (f := q) (g := x)) L
    (tensorDual ((pullback σ).obj L)) ≪≫
      (tensorLeft _).mapIso ((pullback t).mapIso e ≪≫ pullbackUnitIso t) ≪≫ ρ_ _

theorem nonempty_pullback_fst_rigidify_iso_of_isInvertible
    {T P : Scheme.{u}} (σ : T ⟶ P) (q : P ⟶ T) (L : P.Modules) (hL : Scheme.Modules.IsInvertible L)
    (k : Type u) [Field k] (x : Spec (CommRingCat.of k) ⟶ T) :
    Nonempty ((Scheme.Modules.pullback (Limits.pullback.fst q x)).obj
      (Scheme.Modules.rigidify σ q L) ≅
      (Scheme.Modules.pullback (Limits.pullback.fst q x)).obj L) := by
  exact rigidify_local_fibre σ q L hL x

end AlgebraicGeometry.Scheme.Modules
