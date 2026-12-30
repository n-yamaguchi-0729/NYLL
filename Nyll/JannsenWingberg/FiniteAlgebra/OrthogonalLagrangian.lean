/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Perfect orthogonal summands and the dimension criterion for a Lagrangian -/

public section

namespace LinearMap.BilinForm

universe u v w

section Ring

variable {k : Type u} {H : Type v} {V : Type w} [CommRing k]
  [AddCommGroup H] [Module k H] [AddCommGroup V] [Module k V]

/-- The second summand of an orthogonal direct sum with a perfect form carries a
perfect form over the same commutative ring, in its original coordinates.
Each functional extends along the given projection and lifts through the original pairing. -/
theorem exists_perfect_rightSummand {W : Type*} [AddCommGroup W] [Module k W]
    (b : H ≃ₗ[k] Module.Dual k H) (e : (W × V) ≃ₗ[k] H)
    (q : LinearMap.BilinForm k W) (r : LinearMap.BilinForm k V)
    (he : ∀ x y : W × V, b (e x) (e y) = q x.1 y.1 + r x.2 y.2) :
    ∃ d : V ≃ₗ[k] Module.Dual k V, ∀ x y, d x y = r x y := by
  have hSep : r.SeparatingLeft := by
    intro v hv
    have h0 : b (e (0, v)) = b 0 := by
      ext y
      obtain ⟨x, rfl⟩ := e.surjective y
      rw [he, hv, map_zero, LinearMap.zero_apply, add_zero, map_zero, LinearMap.zero_apply]
    have he0 : e (0, v) = e 0 := (b.injective h0).trans (e.map_zero.symm)
    exact congrArg Prod.snd (e.injective he0)
  have hi : Function.Injective r :=
    LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp hSep)
  have hs : Function.Surjective r := by
    intro f
    let ℓ : Module.Dual k H :=
      f.comp ((LinearMap.snd k W V).comp e.symm.toLinearMap)
    let h := b.symm ℓ
    have hh : b h = ℓ := b.apply_symm_apply ℓ
    refine ⟨(e.symm h).2, ?_⟩
    apply LinearMap.ext
    intro y
    calc
      r (e.symm h).2 y = b (e (e.symm h)) (e (0, y)) := by
        rw [he, map_zero, zero_add]
      _ = ℓ (e (0, y)) := by rw [e.apply_symm_apply, hh]
      _ = f y := by
        change f (e.symm (e (0, y))).2 = f y
        rw [e.symm_apply_apply]
  exact ⟨LinearEquiv.ofBijective r ⟨hi, hs⟩, fun _ _ => rfl⟩

end Ring

section Field

variable {k H V : Type*} [Field k] [AddCommGroup H] [Module k H]
  [AddCommGroup V] [Module k V]

/-- A half-dimensional isotropic subspace of a perfect alternating form is its
own orthogonal complement. -/
theorem orthogonal_eq_of_isotropic_finrank
    [FiniteDimensional k V] (b : V ≃ₗ[k] Module.Dual k V)
    (ha : b.toLinearMap.IsAlt) (P : Submodule k V)
    (hIso : ∀ x y : P, b x y = 0)
    (hDim : Module.finrank k V = 2 * Module.finrank k P) :
    LinearMap.BilinForm.orthogonal b.toLinearMap P = P := by
  let B : LinearMap.BilinForm k V := b.toLinearMap
  have hLeft : B.SeparatingLeft := by
    intro v hv
    apply b.injective
    ext x
    exact (hv x).trans (by rw [map_zero, LinearMap.zero_apply])
  have hNondeg : B.Nondegenerate := ⟨hLeft, fun v hv => hLeft v fun x => ha.isRefl x v (hv x)⟩
  have hLe : P ≤ B.orthogonal P := fun x hx y hy => hIso ⟨y, hy⟩ ⟨x, hx⟩
  refine (Submodule.eq_of_le_of_finrank_eq hLe ?_).symm
  rw [B.finrank_orthogonal hNondeg, hDim]
  omega

end Field

end LinearMap.BilinForm
