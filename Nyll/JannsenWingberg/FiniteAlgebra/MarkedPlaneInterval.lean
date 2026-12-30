/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RepresentationTheory.Intertwining
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Projecting an isotropic interval along the marked plane -/

public section

namespace Representation

variable {k G H : Type*} [Field k] [Group G] [AddCommGroup H] [Module k H]

/-- An isotropic subrepresentation in the orthogonal of the marked invariant line
projects to an isotropic subrepresentation of the plane's orthogonal complement.
The projection identifies the quotient by the marked line with this image. -/
theorem exists_markedPlane_interval_projection
    (ρ : Representation k G H) (η : Representation k G k)
    (b : H →ₗ[k] H →ₗ[k] k) (ν w : H) (S P C : Subrepresentation ρ)
    (e : ((trivial k G k).prod η |>.prod S.toRepresentation).Equiv ρ)
    (he : ∀ (x : (k × k) × S.toSubmodule), e x = x.1.1 • ν + x.1.2 • w + x.2)
    (hForm : ∀ (x y : (k × k) × S.toSubmodule),
      b (e x) (e y) = x.1.2 * y.1.1 - x.1.1 * y.1.2 + b x.2 y.2)
    (hC : C.toSubmodule = k ∙ ν) (hP : P.toSubmodule ≤ (b.flip ν).ker)
    (hIso : ∀ x y : P.toSubmodule, b x y = 0) :
    ∃ (D : Subrepresentation P.toRepresentation) (L : Subrepresentation S.toRepresentation),
      D.toSubmodule = C.toSubmodule.comap P.toSubmodule.subtype ∧
      Nonempty (D.quotient.Equiv L.toRepresentation) ∧
      ∀ x y : L.toSubmodule, b (x.val : H) (y.val : H) = 0 := by
  let F := e.symm.toLinearEquiv.toLinearMap.comp P.toSubmodule.subtype
  let f : P.toRepresentation.IntertwiningMap S.toRepresentation :=
    ⟨(LinearMap.snd k (k × k) S.toSubmodule).comp F, fun g => LinearMap.ext fun x => by
      change (e.symm (ρ g x.val)).2 = S.toRepresentation g (e.symm x.val).2
      exact congrArg Prod.snd (DFunLike.congr_fun (e.symm.isIntertwining' g) x.val)⟩
  have hν : e ((1, 0), 0) = ν := by
    rw [he]
    change (1 : k) • ν + (0 : k) • w + 0 = ν
    rw [one_smul, zero_smul, add_zero, add_zero]
  have hCoord (x : P.toSubmodule) : ((F x).1).2 = 0 := by
    have hx : b x.val ν = 0 := hP x.property
    have h := hForm (F x) ((1, 0), 0)
    change b (e (e.symm x.val)) (e ((1, 0), 0)) =
      (F x).1.2 * 1 - (F x).1.1 * 0 + b (F x).2 (0 : H) at h
    rw [e.apply_symm_apply, hν, hx, mul_one, mul_zero, sub_zero, map_zero, add_zero] at h
    exact h.symm
  have hLift (x : P.toSubmodule) : (x : H) = (F x).1.1 • ν + (f x : H) := by
    have h := he (F x)
    change e (e.symm x.val) = (F x).1.1 • ν + (F x).1.2 • w + (f x : H) at h
    rw [e.apply_symm_apply, hCoord x, zero_smul, add_zero] at h
    exact h
  have hKer : f.ker.toSubmodule = C.toSubmodule.comap P.toSubmodule.subtype := by
    ext x
    change f x = 0 ↔ x.val ∈ C.toSubmodule
    rw [hC, Submodule.mem_span_singleton]
    constructor
    · intro hx
      refine ⟨(F x).1.1, ?_⟩
      have h := hLift x
      rw [hx, Submodule.coe_zero, add_zero] at h
      exact h.symm
    · rintro ⟨r, hr⟩
      have hr' : e ((r, 0), 0) = x.val := by
        rw [he, zero_smul, add_zero, Submodule.coe_zero, add_zero, hr]
      change (e.symm x.val).2 = 0
      rw [← hr', e.symm_apply_apply]
  let L := f.range
  let D := f.ker
  let q : (P.toSubmodule ⧸ D.toSubmodule) ≃ₗ[k] L.toSubmodule :=
    f.toLinearMap.quotKerEquivRange
  have hq (x : P.toSubmodule) : (q (Submodule.Quotient.mk x)).val = f x := by
    change (f.toLinearMap.quotKerEquivRange (Submodule.Quotient.mk x)).val = f.toLinearMap x
    rw [LinearMap.quotKerEquivRange_apply_mk]
  let E : D.quotient.Equiv L.toRepresentation := Representation.Equiv.mk q fun g =>
    LinearMap.ext fun z => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective D.toSubmodule z
      change q (D.quotient g (Submodule.Quotient.mk x)) = L.toRepresentation g (q _)
      refine (congrArg q (D.quotient_apply_mk g x)).trans ?_
      apply Subtype.ext
      exact (hq _).trans ((DFunLike.congr_fun (f.isIntertwining' g) x).trans
        (congrArg (S.toRepresentation g) (hq x).symm))
  refine ⟨D, L, hKer, ⟨E⟩, ?_⟩
  rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
  have h := hForm (F x) (F y)
  change b (e (e.symm x.val)) (e (e.symm y.val)) =
    (F x).1.2 * (F y).1.1 - (F x).1.1 * (F y).1.2 + b (f x : H) (f y : H) at h
  rw [e.apply_symm_apply, e.apply_symm_apply, hIso, hCoord x, hCoord y,
    zero_mul, mul_zero, sub_zero, zero_add] at h
  exact h.symm

end Representation
