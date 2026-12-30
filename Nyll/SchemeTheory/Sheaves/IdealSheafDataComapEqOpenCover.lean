/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Cover.Open
import StacksFrontier.AlgebraicGeometry.IdealSheafZariskiGluing

/-!
# Gluing compatible ideal sheaves on an open cover

Ideal sheaves on the members of an open cover glue when their inverse images
agree on common refinements. The ideal on each affine open is determined by
its restrictions to transported affine opens in the cover.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_IdealSheafData_exists_comap_eq_of_openCover

universe u

open _root_.CategoryTheory
open _root_.CategoryTheory.Limits
open _root_.AlgebraicGeometry
open _root_.TopologicalSpace

theorem _root_.AlgebraicGeometry.Scheme.IdealSheafData.exists_comap_eq_of_openCover
    {X : Scheme.{u}} (𝒰 : X.OpenCover) (I : ∀ i, (𝒰.X i).IdealSheafData)
    (hI : ∀ ⦃i j : 𝒰.I₀⦄ ⦃V : Scheme.{u}⦄ (a : V ⟶ 𝒰.X i) (b : V ⟶ 𝒰.X j),
      a ≫ 𝒰.f i = b ≫ 𝒰.f j → (I i).comap a = (I j).comap b) :
    ∃ I₀ : X.IdealSheafData, ∀ i, I₀.comap (𝒰.f i) = I i := by
  let _ : ∀ i, IsOpenImmersion (𝒰.f i) := 𝒰.map_prop
  exact Scheme.IdealSheafData.exists_comap_eq_of_isOpenImmersion 𝒰.f 𝒰.exists_eq I fun i j =>
    hI (pullback.fst (𝒰.f i) (𝒰.f j)) (pullback.snd (𝒰.f i) (𝒰.f j)) pullback.condition
end AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_IdealSheafData_exists_comap_eq_of_openCover
end ProofImplementation
