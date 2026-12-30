/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Nyll.SchemeTheory.ProjectiveSpace.Cover
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceCoherentTwistFlat
public import Nyll.SchemeTheory.Cohomology.Cech.ModulePresheafCechFiniteProper

import StacksFrontier.AlgebraicGeometry.BaseAdicFiltration.Basic
import StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModuleFlat

/-! # Flatness and the dimension bound for Čech cochains of a twist -/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- Flat section modules on affine opens give flat cochains over a flat affine base map. -/
theorem OModulePresheaf.flat_cochain_of_flat_sections
    {A : Type u} [CommRing A] {Z : Scheme.{u}} {f : Z ⟶ Spec (.of A)}
    [Flat f] [IsSeparated f] (F : OModulePresheaf f)
    (sections : ∀ U : Z.affineOpens, Module.Flat Γ(Z, U.val) (F.obj U.val))
    (K : Z.OrderedAffineCover) (i : ℕ) : Module.Flat A (F.cochain K i) := by
  have : ∀ s : K.Idx i, Module.Flat A (F.obj (K.inter s)) := by
    intro s
    let U := K.affineInter f s
    let := Scheme.TwoAffineOpenCover.algebraOfHom f U.val
    have : Module.Flat A Γ(Z, U.val) := Stacks.BaseAdicFiltration.flat_sections_of_flat f U
    have := sections U
    have := F.isScalarTower U.val
    exact Module.Flat.trans A Γ(Z, U.val) (F.obj U.val)
  exact Stacks.Cech.flat_pi_of_finite (fun s : K.Idx i => F.obj (K.inter s))

namespace ProjSpace

attribute [local instance] MvPolynomial.gradedAlgebra

theorem flat_cochain_twist_and_subsingleton_cochain_of_flat
    {A : Type u} [CommRing A] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsClosedImmersion ι]
    (hfl : Flat (ι ≫ π A n)) (d : ℕ) :
    (∀ i : ℕ, Module.Flat A ((twist (ι ≫ π A n) ι d).cochain (stdCoverPullback ι) i)) ∧
    (∀ i : ℕ, n + 1 ≤ i →
      Subsingleton ((twist (ι ≫ π A n) ι d).cochain (stdCoverPullback ι) i)) := by
  let F := twist (ι ≫ π A n) ι d
  let K := stdCoverPullback ι
  have : Flat (ι ≫ π A n) := hfl
  have card : Fintype.card K.ι = n + 1 := by
    change Fintype.card (ULift.{u} (Fin (n + 1))) = n + 1
    rw [Fintype.card_ulift, Fintype.card_fin]
  exact ⟨F.flat_cochain_of_flat_sections (isCoherent_twist_and_flat (ι ≫ π A n) ι d).2 K,
    fun _ bound => F.subsingleton_cochain_of_card_le K (card.le.trans bound)⟩

end ProjSpace

end AlgebraicGeometry
