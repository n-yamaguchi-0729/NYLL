/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.FiniteAlgebra.IsotropicProjection
public import Nyll.JannsenWingberg.FiniteAlgebra.ProjectiveLagrangian
public import Nyll.JannsenWingberg.FiniteAlgebra.ProjectiveTensor
public import Mathlib.RepresentationTheory.Intertwining

/-! # An equivariant isotropic projector supplies a projective Lagrangian -/

public section

namespace Representation

open scoped MonoidAlgebra

variable {k G M : Type*} [Field k] [Group G] [Finite G]
  [AddCommGroup M] [Module k M] [Finite M]

/-- An equivariant projector with isotropic image and complement constructs the
projective Lagrangian and a hyperbolic isometry for the original form. -/
theorem exists_hyperbolic_isometry_of_isotropic_projector
    (τ : Representation k G k) (ρ : Representation k G M)
    [Module.Projective k[G] ρ.asModule]
    (η : G →* kˣ) (hτ : ∀ g x, τ g x = (η g : k) * x) (hTwo : (2 : k) ≠ 0)
    (b : M ≃ₗ[k] Module.Dual k M) (hb : ∀ x, b x x = 0)
    (hCov : ∀ g x y, b (ρ g x) (ρ g y) = (η g : k) * b x y)
    (P : ρ.IntertwiningMap ρ) (hP : P.toLinearMap.comp P.toLinearMap = P.toLinearMap)
    (hIso : ∀ x y, b (P x) (P y) = 0)
    (hIsoCompl : ∀ x y, b (x - P x) (y - P y) = 0) :
    let L := P.range
    Module.Projective k[G] L.toRepresentation.asModule ∧
      ∃ e : (hyperbolic τ L.toRepresentation).Equiv ρ,
        (∀ x : L.toSubmodule, e (x, 0) = x.val) ∧
        ∀ x y, b (e x) (e y) = hyperbolicForm x y := by
  intro L
  let i : L.toRepresentation.IntertwiningMap ρ :=
    ⟨L.toSubmodule.subtype, fun _ => rfl⟩
  let r : ρ.IntertwiningMap L.toRepresentation :=
    { toLinearMap := P.toLinearMap.rangeRestrict
      isIntertwining' g := LinearMap.ext fun x =>
        Subtype.ext (DFunLike.congr_fun (P.isIntertwining' g) x) }
  have hRetr (x : L.toSubmodule) : r (i x) = x := by
    apply Subtype.ext
    obtain ⟨y, hy⟩ := x.property
    change P.toLinearMap x.val = x.val
    rw [← hy]
    exact LinearMap.congr_fun hP y
  have hProjective : Module.Projective k[G] L.toRepresentation.asModule :=
    JannsenWingberg.projective_of_intertwining_retract i r hRetr
  have hOrth : LinearMap.BilinForm.orthogonal b.toLinearMap L.toSubmodule =
      L.toSubmodule :=
    LinearMap.BilinForm.orthogonal_range_eq_of_isotropic_complement b hb
      P.toLinearMap hIso hIsoCompl
  have hExact : (b.toLinearMap.flip.compl₂ i.toLinearMap).ker = i.toLinearMap.range := by
    have hKer : (b.toLinearMap.flip.compl₂ i.toLinearMap).ker =
        LinearMap.BilinForm.orthogonal b.toLinearMap L.toSubmodule := by
      ext x
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      constructor
      · intro hx y hy
        exact DFunLike.congr_fun (LinearMap.mem_ker.mp hx) (⟨y, hy⟩ : L.toSubmodule)
      · intro hx
        apply LinearMap.mem_ker.mpr
        apply LinearMap.ext
        intro y
        exact hx y.val y.property
    rw [hKer, hOrth]
    exact (Submodule.range_subtype L.toSubmodule).symm
  obtain ⟨e, he, hForm⟩ := exists_hyperbolic_isometry_of_projective_lagrangian
    τ L.toRepresentation ρ η hτ hTwo b hb hCov i Subtype.val_injective hExact
  exact ⟨hProjective, e, he, hForm⟩

end Representation
