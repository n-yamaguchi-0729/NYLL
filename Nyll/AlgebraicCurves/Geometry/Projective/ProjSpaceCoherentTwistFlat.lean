/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Flat.Localization
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjTwistDatum
public import Nyll.SchemeTheory.Cohomology.Sheaves.BasicOpenLocalization
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceQuasicoherentTwist
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceLinearEquivTwistObj

/-! # Flatness of coherent twists on projective space -/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry

/-- A quasicoherent presheaf with a basis of trivializing principal opens
has finite flat sections on every affine. The span is formed from the
trivializations themselves, independently of the choice of a cover. -/
theorem OModulePresheaf.finite_flat_of_local_basis
    {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)}
    (F : OModulePresheaf f) (qc : F.IsQuasicoherent) (U : X.affineOpens)
    (basis : ∀ x ∈ U.val, ∃ a : Γ(X, U.val), x ∈ X.basicOpen a ∧
      Nonempty (F.obj (X.basicOpen a) ≃ₗ[Γ(X, X.basicOpen a)] Γ(X, X.basicOpen a))) :
    Module.Finite Γ(X, U.val) (F.obj U.val) ∧ Module.Flat Γ(X, U.val) (F.obj U.val) := by
  let S : Set Γ(X, U.val) := {a | Nonempty
    (F.obj (X.basicOpen a) ≃ₗ[Γ(X, X.basicOpen a)] Γ(X, X.basicOpen a))}
  have span : Ideal.span S = ⊤ := by
    rw [← U.property.self_le_iSup_basicOpen_iff]
    intro x hx
    obtain ⟨a, mem, e⟩ := basis x hx
    exact Opens.mem_iSup.mpr ⟨⟨a, e⟩, mem⟩
  let : ∀ a : S, Module Γ(X, U.val) (F.obj (X.basicOpen a.val)) :=
    fun a => F.chartModule U a.val
  have : ∀ a : S, IsScalarTower Γ(X, U.val) Γ(X, X.basicOpen a.val) (F.obj (X.basicOpen a.val)) :=
    fun _ => IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : ∀ a : S, IsLocalization.Away a.val Γ(X, X.basicOpen a.val) :=
    fun a => U.property.isLocalization_basicOpen a.val
  let leg := fun a : S => F.chartRes U a.val
  have : ∀ a : S, IsLocalizedModule.Away a.val (leg a) :=
    fun a => qc.localized U a.val
  constructor
  · refine Module.Finite.of_localizationSpan' S span
      (Rₚ := fun a : S => Γ(X, X.basicOpen a.val))
      (Mₚ := fun a : S => F.obj (X.basicOpen a.val)) leg fun a => ?_
    obtain ⟨e⟩ := a.property
    exact Module.Finite.equiv e.symm
  · refine Module.flat_of_isLocalized_span _ _ S span
      (fun a : S => F.obj (X.basicOpen a.val)) leg fun a => ?_
    obtain ⟨e⟩ := a.property
    have : Module.Flat Γ(X, U.val) Γ(X, X.basicOpen a.val) :=
      IsLocalization.flat _ (Submonoid.powers a.val)
    exact Module.Flat.of_linearEquiv (e.restrictScalars Γ(X, U.val))

namespace ProjSpace

theorem isCoherent_twist_and_flat
    {A : Type u} [CommRing A] {N : ℕ} {X : Scheme.{u}}
    (π : X ⟶ Spec (.of A)) [IsSeparated π]
    (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)) [IsAffineHom φ] (m : ℕ) :
    (ProjSpace.twist π φ m).IsCoherent ∧
      ∀ U : X.affineOpens, Module.Flat Γ(X, U.val) ((ProjSpace.twist π φ m).obj U.val) := by
  let charts := stdCoverPullback φ
  have localData (U : X.affineOpens) :
      Module.Finite Γ(X, U.val) ((twist π φ m).obj U.val) ∧
      Module.Flat Γ(X, U.val) ((twist π φ m).obj U.val) := by
    refine (twist π φ m).finite_flat_of_local_basis (isQuasicoherent_twist π φ m) U ?_
    intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp
      (show x ∈ ⨆ i, charts.U i by rw [charts.iSup_eq_top]; trivial)
    obtain ⟨a, sub, mem⟩ := U.property.exists_basicOpen_le ⟨x, hi⟩ hx
    obtain ⟨e, _⟩ := exists_linearEquiv_twistObj_of_le_pullbackChart π φ m (i := i.down) sub
    exact ⟨a, mem, ⟨e⟩⟩
  exact ⟨fun U => (localData U).1, fun U => (localData U).2⟩

end ProjSpace

end AlgebraicGeometry
