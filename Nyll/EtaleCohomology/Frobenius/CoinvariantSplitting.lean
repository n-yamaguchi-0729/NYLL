/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Trace

/-!
# Splitting via geometric coinvariants

An injection on coinvariants from endomorphisms of `A` to maps `A → V` lets us
extend the trace on `End A` to an invariant functional on `Hom(A, V)`. Evaluating
on rank-one maps gives an equivariant retraction `V → A`.
-/

@[expose] public section

namespace EtaleCohomology

open Representation

variable {k H A V : Type*} [Field k] [Group H]
  [AddCommGroup A] [Module k A] [AddCommGroup V] [Module k V]
  {ρ : Representation k H A} {σ : Representation k H V}

/-- Postcomposition with an equivariant map, with the conjugation actions on both spaces. -/
def endomorphismsToHom (i : IntertwiningMap ρ σ) :
    IntertwiningMap (linHom ρ ρ) (linHom ρ σ) where
  toLinearMap := LinearMap.compRight k i.toLinearMap
  isIntertwining' g := by
    refine LinearMap.ext fun f => LinearMap.ext fun x => ?_
    exact IntertwiningMap.isIntertwining ρ σ i g (f (ρ g⁻¹ x))

private theorem trace_invariant [FiniteDimensional k A] (ρ : Representation k H A) (g : H) :
    LinearMap.trace k A ∘ₗ linHom ρ ρ g = LinearMap.trace k A := by
  ext f
  rw [LinearMap.comp_apply, linHom_apply, LinearMap.trace_comp_cycle]
  have he : ρ g⁻¹ ∘ₗ ρ g = LinearMap.id := LinearMap.ext (ρ.inv_self_apply g)
  rw [he, LinearMap.comp_id]

/-- If postcomposition induces an injection on coinvariants, the original map has an
equivariant left inverse. Only its source needs to be finite dimensional. -/
theorem exists_retraction_of_coinvariants_injective [FiniteDimensional k A]
    (i : IntertwiningMap ρ σ)
    (hi : Function.Injective (Coinvariants.map _ _ (endomorphismsToHom i))) :
    ∃ p : IntertwiningMap σ ρ, Function.LeftInverse p i := by
  let tr := Coinvariants.lift (linHom ρ ρ) (LinearMap.trace k A) (trace_invariant ρ)
  obtain ⟨F, hF⟩ := LinearMap.dualMap_surjective_of_injective hi tr
  let f := F ∘ₗ Coinvariants.mk (linHom ρ σ)
  have hf (g : H) (u : A →ₗ[k] V) : f (linHom ρ σ g u) = f u := by
    simp only [f, LinearMap.comp_apply, Coinvariants.mk_self_apply]
  have hext (u : A →ₗ[k] A) : f (i.toLinearMap ∘ₗ u) = LinearMap.trace k A u :=
    LinearMap.congr_fun hF (Coinvariants.mk (linHom ρ ρ) u)
  -- For each v, the functional φ ↦ f(v ⊗ φ) on the dual of A represents p(v).
  let rankOne : Module.Dual k A →ₗ[k] V →ₗ[k] (A →ₗ[k] V) := LinearMap.smulRightₗ
  let p : V →ₗ[k] A := (Module.evalEquiv k A).symm.toLinearMap ∘ₗ (rankOne.compr₂ f).flip
  have hp (φ : Module.Dual k A) (v : V) : φ (p v) = f (φ.smulRight v) :=
    Module.apply_evalEquiv_symm_apply k A φ ((rankOne.compr₂ f).flip v)
  have equivariant (g : H) (v : V) : p (σ g v) = ρ g (p v) := by
    apply (Module.evalEquiv k A).injective
    refine LinearMap.ext fun φ => ?_
    change φ (p (σ g v)) = (φ ∘ₗ ρ g) (p v)
    rw [hp, hp, ← hf g ((φ ∘ₗ ρ g).smulRight v)]
    congr 1
    ext x
    simp only [linHom_apply, LinearMap.comp_apply, LinearMap.smulRight_apply,
      ρ.self_inv_apply, map_smul]
  refine ⟨p.intertwiningMap_of_isIntertwiningMap σ ρ equivariant, fun a => ?_⟩
  apply (Module.evalEquiv k A).injective
  refine LinearMap.ext fun φ => ?_
  change φ (p (i a)) = φ a
  have hcomp : φ.smulRight (i a) = i.toLinearMap ∘ₗ φ.smulRight a := by
    ext x
    rw [LinearMap.comp_apply, LinearMap.smulRight_apply, LinearMap.smulRight_apply, map_smul]
    rfl
  rw [hp, hcomp, hext, LinearMap.trace_smulRight]

/-- The equivariant inclusion of a subrepresentation into its ambient representation. -/
def subrepresentationInclusion (W : Subrepresentation σ) :
    IntertwiningMap W.toRepresentation σ where
  toLinearMap := W.toSubmodule.subtype
  isIntertwining' _ := rfl

/-- The kernel of the equivariant retraction is a stable complement. -/
theorem isComplemented_of_coinvariants_injective [FiniteDimensional k V]
    (W : Subrepresentation σ)
    (hi : Function.Injective
      (Coinvariants.map _ _ (endomorphismsToHom (subrepresentationInclusion W)))) :
    IsComplemented W := by
  obtain ⟨p, hp⟩ := exists_retraction_of_coinvariants_injective (subrepresentationInclusion W) hi
  have h := LinearMap.isCompl_of_proj (p := W.toSubmodule) (f := p.toLinearMap) hp
  exact ⟨p.ker, IsCompl.of_eq (Subrepresentation.ext h.inf_eq_bot)
    (Subrepresentation.ext h.sup_eq_top)⟩

variable {B : Type*} [AddCommGroup B] [Module k B] {τ : Representation k H B}

/-- Coinvariants are exact in the middle of a right exact sequence. The differences
generating the relations in the quotient all lift along the surjection. -/
theorem exact_coinvariants_of_surjective (i : IntertwiningMap ρ σ) (q : IntertwiningMap σ τ)
    (he : Function.Exact i q) (hq : Function.Surjective q) :
    Function.Exact (Coinvariants.map _ _ i) (Coinvariants.map _ _ q) := by
  have lift : Coinvariants.ker τ ≤ (Coinvariants.ker σ).map q.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g, y⟩, rfl⟩
    obtain ⟨v, rfl⟩ := hq y
    refine Submodule.mem_map.mpr ⟨_, Coinvariants.sub_mem_ker g v, ?_⟩
    change q (σ g v - v) = τ g (q v) - q v
    rw [map_sub, IntertwiningMap.isIntertwining σ τ q]
  intro y
  constructor
  · obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective σ y
    rw [Coinvariants.map_mk, Coinvariants.mk_eq_zero]
    intro hv
    obtain ⟨z, hz, hqz⟩ := Submodule.mem_map.mp (lift hv)
    change q z = q v at hqz
    obtain ⟨x, hx⟩ := (he (v - z)).mp (by rw [map_sub, hqz, sub_self])
    refine ⟨Coinvariants.mk ρ x, ?_⟩
    rw [Coinvariants.map_mk, hx, map_sub, (Coinvariants.mk_eq_zero σ).mpr hz, sub_zero]
  · rintro ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := Coinvariants.mk_surjective ρ x
    rw [Coinvariants.map_mk, Coinvariants.map_mk, he.apply_apply_eq_zero, map_zero]

private theorem injective_of_exact_finrank [FiniteDimensional k A] [FiniteDimensional k V]
    [FiniteDimensional k B] (i : A →ₗ[k] V) (q : V →ₗ[k] B) (he : Function.Exact i q)
    (hdim : Module.finrank k V = Module.finrank k A + Module.finrank k B) :
    Function.Injective i := by
  have hq := q.finrank_range_add_finrank_ker
  rw [he.linearMap_ker_eq] at hq
  have hi := i.finrank_range_add_finrank_ker
  have hle := (LinearMap.range q).finrank_le
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  omega

/-- Additivity of the three dimensions of geometric coinvariants suffices to split
the inclusion of `W`. This uses no choice of a natural isomorphism with top cohomology. -/
theorem isComplemented_of_coinvariants_finrank [FiniteDimensional k V] (W : Subrepresentation σ)
    (hdim : Module.finrank k (linHom W.toRepresentation σ).Coinvariants =
      Module.finrank k (linHom W.toRepresentation W.toRepresentation).Coinvariants +
      Module.finrank k (linHom W.toRepresentation W.quotient).Coinvariants) :
    IsComplemented W := by
  let i := endomorphismsToHom (subrepresentationInclusion W)
  let q : IntertwiningMap (linHom W.toRepresentation σ) (linHom W.toRepresentation W.quotient) :=
    { toLinearMap := LinearMap.compRight k W.toSubmodule.mkQ
      isIntertwining' := fun _ => rfl }
  have hq : Function.Surjective q := by
    obtain ⟨s, hs⟩ :=
      W.toSubmodule.mkQ.exists_rightInverse_of_surjective W.toSubmodule.range_mkQ
    intro f
    refine ⟨s ∘ₗ f, ?_⟩
    change W.toSubmodule.mkQ ∘ₗ s ∘ₗ f = f
    rw [← LinearMap.comp_assoc, hs, LinearMap.id_comp]
  have he : Function.Exact i q := by
    intro f
    constructor
    · intro hf
      have hmem (x : W.toSubmodule) : f x ∈ W.toSubmodule :=
        (Submodule.Quotient.mk_eq_zero W.toSubmodule).mp (LinearMap.congr_fun hf x)
      exact ⟨f.codRestrict W.toSubmodule hmem, rfl⟩
    · rintro ⟨u, rfl⟩
      exact LinearMap.ext fun x =>
        (Submodule.Quotient.mk_eq_zero W.toSubmodule).mpr (u x).property
  apply isComplemented_of_coinvariants_injective W
  exact injective_of_exact_finrank _ _ (exact_coinvariants_of_surjective i q he hq) hdim

/-- Right exactness also computes the kernel in the middle using the
original domain, before dividing it by the subgroup of differences. -/
theorem exact_mk_comp_of_surjective (i : IntertwiningMap ρ σ) (q : IntertwiningMap σ τ)
    (he : Function.Exact i q) (hq : Function.Surjective q) :
    Function.Exact ((Coinvariants.mk σ).comp i.toLinearMap) (Coinvariants.map _ _ q) := by
  have h := exact_coinvariants_of_surjective i q he hq
  intro x
  rw [h x]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨y, rfl⟩ := Coinvariants.mk_surjective ρ z
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨Coinvariants.mk ρ y, rfl⟩

/-- If the subrepresentation is constant, dimension additivity for the
three top compact support groups amounts to injectivity into coinvariants.
The quotient representation is the one in the original short exact sequence. -/
theorem disjoint_coinvariants_ker_of_finrank [FiniteDimensional k A]
    [FiniteDimensional k V] [FiniteDimensional k B]
    (i : IntertwiningMap ρ σ) (q : IntertwiningMap σ τ)
    (he : Function.Exact i q) (hq : Function.Surjective q)
    (hdim : Module.finrank k σ.Coinvariants =
      Module.finrank k A + Module.finrank k τ.Coinvariants) :
    Disjoint (LinearMap.range i.toLinearMap) (Coinvariants.ker σ) := by
  have hinj := injective_of_exact_finrank _ _ (exact_mk_comp_of_surjective i q he hq) hdim
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨x, rfl⟩ hx
  have hz : x = 0 := hinj (((Coinvariants.mk_eq_zero σ).mpr hx).trans (map_zero _).symm)
  rw [hz, map_zero]

end EtaleCohomology
