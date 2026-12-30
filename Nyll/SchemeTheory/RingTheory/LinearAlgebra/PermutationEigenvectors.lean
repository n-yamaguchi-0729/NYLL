/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.LinearAlgebra.PeriodicQuotient
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Eigenspaces on an extension by a permutation representation -/

public section

universe u v

open Function Module

namespace LinearMap

variable {K : Type u} [Field K] {P : Type v} [AddCommGroup P] [Module K P]
    {V : Type*} [AddCommGroup V] [Module K V]
    {B : Module.End K P} {T : Module.End K V} {q : K}
    {J : Type*} [Fintype J]
    (j : P →ₗ[K] V) (R : V →ₗ[K] (J → K)) (hex : j.range = R.ker)
    (hT : ∀ y, T (j y) = j (B y)) (hb : ∀ y, B y = q • y → y = 0)

include hex hT hb in
/-- For a scalar-permutation action on a sum-zero quotient, one may
prescribe any invariant sum-zero vector on the quotient as the residue
of an eigenvector upstairs if the kernel has no such eigenvector. -/
theorem exists_eigenspace_residues [Module.Finite K P]
    (hr : ∀ v : J → K, ∑ i, v i = 0 → v ∈ R.range)
    (e : J → J) (he : ∀ x i, R (T x) i = q * R x (e i))
    (v : J → K) (hv : ∑ i, v i = 0) (h : ∀ i, v (e i) = v i) :
    ∃ x : T.eigenspace q, R x.val = v := by
  obtain ⟨x, rfl⟩ := hr v hv
  have hx : R (T x) = q • R x := by
    funext i
    rw [he, h]
    rfl
  obtain ⟨y, hy, hy'⟩ := exists_lift_eigenvector_of_no_eigenvalue j R hex hT hb x hx
  exact ⟨⟨y, Module.End.mem_eigenspace_iff.mpr hy⟩, hy'⟩

omit [Fintype J] in
include hex hT hb in
/-- Restriction to the quotient detects eigenvectors with eigenvalue
absent on the embedded kernel. -/
theorem comp_eigenspace_injective (hj : Injective j) :
    Injective (R.comp (T.eigenspace q).subtype) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hm : x.val ∈ R.ker := hx
  rw [← hex] at hm
  obtain ⟨y, hy⟩ := hm
  have hby : B y = q • y := by
    apply hj
    rw [← hT, map_smul, hy]
    exact Module.End.mem_eigenspace_iff.mp x.property
  have hy' := hb y hby
  exact Subtype.ext (hy.symm.trans (hy' ▸ map_zero j))

/-- Invariant residues yield a linear map to one coordinate per
part of an invariant partition. Its image contains the hyperplane
with multiplicities of the fibres as coefficients. -/
theorem exists_hyperplane_of_residues
    {ι : Type*} (p : J → ι) (hp : Surjective p)
    (h : ∀ f : ι → K, ∑ i, f (p i) = 0 → f ∘ p ∈ R.range) :
    ∃ (r : V →ₗ[K] (ι → K)) (L : (ι → K) →ₗ[K] K), L.ker ≤ r.range := by
  let r : V →ₗ[K] (ι → K) :=
    { toFun := fun v i ↦ R v (hp i).choose
      map_add' := fun x y ↦ funext fun i ↦ congrFun (map_add R x y) (hp i).choose
      map_smul' := fun c x ↦ funext fun i ↦ congrFun (map_smul R c x) (hp i).choose }
  let L : (ι → K) →ₗ[K] K :=
    { toFun := fun f ↦ ∑ i, f (p i)
      map_add' := fun f g ↦ Finset.sum_add_distrib
      map_smul' := fun c f ↦ (Finset.mul_sum _ _ _).symm }
  refine ⟨r, L, ?_⟩
  intro f hf
  obtain ⟨v, hv⟩ := h f hf
  refine ⟨v, ?_⟩
  funext i
  change R v (hp i).choose = f i
  rw [hv, Function.comp_apply, (hp i).choose_spec]

end LinearMap
