/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.FiniteAlgebra.ProjectiveLagrangian
import Nyll.JannsenWingberg.FiniteAlgebra.MarkedPlaneInterval
import Nyll.JannsenWingberg.FiniteAlgebra.OrthogonalLagrangian
import Nyll.JannsenWingberg.FiniteAlgebra.ProjectiveTensor

/-! # The hyperbolic form on the complement of the marked plane -/

public section

namespace Representation

open scoped MonoidAlgebra

variable {k G H : Type*} [Field k] [Group G] [Finite G] [AddCommGroup H] [Module k H]

/-- A projective half-dimensional isotropic interval gives a hyperbolic isometry
of the plane's orthogonal complement, with the interval quotient as first factor.
The form on the complement is the restriction of the original alternating pairing. -/
theorem exists_hyperbolic_isometry_of_markedPlane_interval
    (ρ : Representation k G H) (τ : Representation k G k)
    (χ : G →* kˣ) (hτ : ∀ g x, τ g x = (χ g : k) * x) (hTwo : (2 : k) ≠ 0)
    (b : H ≃ₗ[k] Module.Dual k H) (hb : ∀ x, b x x = 0)
    (hAction : ∀ g x y, b (ρ g x) (ρ g y) = (χ g : k) * b x y)
    (ν w : H) (S P C : Subrepresentation ρ) [Finite S.toSubmodule]
    (e : ((trivial k G k).prod τ |>.prod S.toRepresentation).Equiv ρ)
    (he : ∀ (x : (k × k) × S.toSubmodule), e x = x.1.1 • ν + x.1.2 • w + x.2)
    (hForm : ∀ (x y : (k × k) × S.toSubmodule),
      b (e x) (e y) = x.1.2 * y.1.1 - x.1.1 * y.1.2 + b x.2 y.2)
    (hC : C.toSubmodule = k ∙ ν) (hP : P.toSubmodule ≤ (b.toLinearMap.flip ν).ker)
    (hIso : ∀ x y : P.toSubmodule, b x y = 0)
    (D : Subrepresentation P.toRepresentation)
    (hD : D.toSubmodule = C.toSubmodule.comap P.toSubmodule.subtype)
    [Module.Projective k[G] D.quotient.asModule]
    (hDim : Module.finrank k S.toSubmodule = 2 * Module.finrank k (P.toSubmodule ⧸ D.toSubmodule)) :
    ∃ f : (hyperbolic τ D.quotient).Equiv S.toRepresentation,
      ∀ x y, b (f x : H) (f y : H) = hyperbolicForm x y := by
  obtain ⟨D', L, hD', ⟨E⟩, hLIso⟩ :=
    exists_markedPlane_interval_projection ρ τ b.toLinearMap ν w S P C e he hForm hC hP hIso
  have hDD' : D' = D := Subrepresentation.toSubmodule_injective (hD'.trans hD.symm)
  subst D'
  let : Module.Projective k[G] L.toRepresentation.asModule :=
    JannsenWingberg.projective_of_intertwining_retract E.symm.toIntertwiningMap
      E.toIntertwiningMap E.apply_symm_apply
  let : FiniteDimensional k S.toSubmodule := Module.Finite.of_finite
  let q : LinearMap.BilinForm k (k × k) :=
    (LinearMap.snd k k k).smulRight (LinearMap.fst k k k) -
      (LinearMap.fst k k k).smulRight (LinearMap.snd k k k)
  let r : LinearMap.BilinForm k S.toSubmodule :=
    LinearMap.BilinForm.restrict b.toLinearMap S.toSubmodule
  obtain ⟨d, hd⟩ := LinearMap.BilinForm.exists_perfect_rightSummand b e.toLinearEquiv q r hForm
  have hd' (x y : S.toSubmodule) : d x y = b x.val y.val := hd x y
  have hAlt (x : S.toSubmodule) : d x x = 0 := (hd' x x).trans (hb x.val)
  have hEquiv (g : G) (x y : S.toSubmodule) :
      d (S.toRepresentation g x) (S.toRepresentation g y) = (χ g : k) * d x y := by
    rw [hd', hd']
    exact hAction g x.val y.val
  have hRank : Module.finrank k S.toSubmodule = 2 * Module.finrank k L.toSubmodule :=
    hDim.trans (congrArg (2 * ·) E.toLinearEquiv.finrank_eq)
  have hLag := LinearMap.BilinForm.orthogonal_eq_of_isotropic_finrank d hAlt L.toSubmodule
    (fun x y => (hd' x.val y.val).trans (hLIso x y)) hRank
  let i : L.toRepresentation.IntertwiningMap S.toRepresentation :=
    ⟨L.toSubmodule.subtype, fun _ => rfl⟩
  have hi : Function.Injective i := Subtype.val_injective
  have hExact : (d.toLinearMap.flip.compl₂ i.toLinearMap).ker = i.toLinearMap.range := by
    have hKer : (d.toLinearMap.flip.compl₂ i.toLinearMap).ker =
        LinearMap.BilinForm.orthogonal d.toLinearMap L.toSubmodule := by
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
    rw [hKer, hLag]
    exact (Submodule.range_subtype L.toSubmodule).symm
  obtain ⟨F, _, hF⟩ := exists_hyperbolic_isometry_of_projective_lagrangian τ L.toRepresentation
    S.toRepresentation χ hτ hTwo d hAlt hEquiv i hi hExact
  let A := hyperbolicCongr τ D.quotient L.toRepresentation E
  refine ⟨A.trans F, fun x y => ?_⟩
  exact (hd' (F (A x)) (F (A y))).symm.trans
    ((hF (A x) (A y)).trans (hyperbolicCongr_form τ D.quotient L.toRepresentation E x y))

end Representation
