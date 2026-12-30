/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Symmetric.Realization

/-!
# Roots with a prescribed stabilizer

A primitive element of the fixed field of a subgroup of a finite Galois
group has precisely that stabilizer. When the group is symmetric, taking
a point stabilizer gives a minimal polynomial whose roots carry the
natural permutation action.
-/

@[expose] public section

namespace HilbertianFields.Symmetric

open IntermediateField Polynomial

variable {K E ι : Type*} [Field K] [Field E] [Algebra K E]
  [FiniteDimensional K E] [IsGalois K E]

/-- Each subgroup of a finite Galois group is the stabilizer of a single
element of the extension. -/
theorem exists_element_with_stabilizer (H : Subgroup Gal(E/K)) :
    ∃ x : E, ∀ g : Gal(E/K), g x = x ↔ g ∈ H := by
  let F := fixedField H
  obtain ⟨y, hy⟩ := Field.exists_primitive_element K F
  have hx : adjoin K {y.val} = F := by
    have h := congrArg (fun S : IntermediateField K F ↦ S.map F.val) hy
    rw [adjoin_map, Set.image_singleton, IntermediateField.map_top, fieldRange_val] at h
    exact h
  refine ⟨y.val, fun g ↦ ⟨fun h ↦ ?_, (mem_fixedField_iff H y.val).mp y.property g⟩⟩
  rw [← fixingSubgroup_fixedField H, IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  change z ∈ F at hz
  rw [← hx] at hz
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff K z).mp hz
  rw [map_div₀, ← aeval_algHom_apply, ← aeval_algHom_apply, h]

/-- In a finite Galois extension with symmetric Galois group, there is an
element whose conjugates afford the natural permutation representation. -/
theorem exists_equivariant_minpoly [Nonempty ι] (e : Gal(E/K) ≃* Equiv.Perm ι) :
    ∃ (x : E) (r : ι ≃ (minpoly K x).rootSet E),
      ∀ (g : Gal(E/K)) (i : ι), g (r i).val = (r (e g i)).val := by
  classical
  obtain ⟨a⟩ := ‹Nonempty ι›
  let H := (MulAction.stabilizer (Equiv.Perm ι) a).comap e.toMonoidHom
  obtain ⟨x, hx⟩ := exists_element_with_stabilizer H
  have hfix (g : Gal(E/K)) : g x = x ↔ e g a = a := hx g
  have hconj (g h : Gal(E/K)) : g x = h x ↔ e g a = e h a := by
    have h₁ : (h⁻¹ * g) x = x ↔ g x = h x := by
      rw [← h.injective.eq_iff, ← AlgEquiv.mul_apply, mul_inv_cancel_left]
    have h₂ : e (h⁻¹ * g) a = a ↔ e g a = e h a := by
      rw [← (e h).injective.eq_iff, map_mul, map_inv, ← Equiv.Perm.mul_apply,
        mul_inv_cancel_left]
    exact h₁.symm.trans ((hfix (h⁻¹ * g)).trans h₂)
  let σ (i : ι) := e.symm (Equiv.swap a i)
  have he (i : ι) : e (σ i) a = i := by
    dsimp only [σ]
    rw [e.apply_symm_apply, Equiv.swap_apply_left]
  have hi := minpoly.irreducible (IsGalois.integral K x)
  let f : ι → (minpoly K x).rootSet E := fun i ↦
    ⟨σ i x, mem_rootSet.mpr ⟨hi.ne_zero, minpoly.aeval_algHom K (σ i).toAlgHom x⟩⟩
  have hb : Function.Bijective f := by
    constructor
    · intro i j hij
      exact (he i).symm.trans (((hconj _ _).mp (congrArg Subtype.val hij)).trans (he j))
    · intro y
      have h := minpoly.eq_of_irreducible_of_monic hi (mem_rootSet.mp y.property).2
        (minpoly.monic (IsGalois.integral K x))
      obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit E).mp h.symm
      exact ⟨e g a, Subtype.ext (((hconj _ _).mpr (he (e g a))).trans hg)⟩
  refine ⟨x, Equiv.ofBijective f hb, fun g i ↦ ?_⟩
  change g (σ i x) = σ (e g i) x
  rw [← AlgEquiv.mul_apply, hconj, map_mul, Equiv.Perm.mul_apply, he, he]

end HilbertianFields.Symmetric
