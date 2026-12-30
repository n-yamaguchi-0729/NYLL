/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Frobenius.ContinuousCoefficients
public import Nyll.EtaleCohomology.Frobenius.DisjointWeights
public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Invariants
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Transport to the contragredient representation

The invariant-cycle argument only needs nondegeneracy against invariant
functionals. Pass to the dual before taking geometric coinvariants.
-/

public section

open Representation Stacks.EtaleCohomology

namespace EtaleCohomology

variable {k G H V W : Type*} [Field k] [Group G] [Group H] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (ρ : Representation k G V)

/-- Continuity of all coefficients passes to the contragredient. -/
theorem ContinuousCoefficients.dual [FiniteDimensional k V] [TopologicalSpace G]
    [ContinuousInv G] [TopologicalSpace k] (h : ContinuousCoefficients ρ) :
    ContinuousCoefficients ρ.dual := by
  intro f u
  obtain ⟨x, rfl⟩ := (Module.evalEquiv k V).surjective u
  exact (h x f).comp continuous_inv

/-- The common absolute value is inverted by taking the dual. -/
theorem norm_eq_inv_of_dual [FiniteDimensional k V] (ι : k →+* ℂ)
    (g : G) {c : ℝ} (h : ∀ z : ℂ, ((ρ g).charpoly.map ι).IsRoot z → ‖z‖ = c)
    (z : ℂ) (hz : ((ρ.dual g).charpoly.map ι).IsRoot z) : ‖z‖ = c⁻¹ := by
  let B : Module.Dual k V →ₗ[k] V →ₗ[k] k := LinearMap.id
  have : B.IsPerfPair := LinearMap.IsPerfPair.of_bijective B Function.bijective_id
  have he (f : Module.Dual k V) (v : V) : B (ρ.dual g f) (ρ g v) = 1 * B f v := by
    change f (ρ g⁻¹ (ρ g v)) = 1 * f v
    rw [ρ.inv_self_apply, one_mul]
  have hr := (isRoot_div_charpoly_of_isPerfPair (B := B) (f := ρ.dual g)
    (g := ρ g) he one_ne_zero ι hz).2
  rw [map_one, one_div] at hr
  rw [← h _ hr, norm_inv, inv_inv]

/-- An injective intertwiner into a restriction along a homomorphism
with given image preserves the injectivity criterion for fixed vectors. -/
theorem disjoint_invariants_of_range (S : Subgroup G) (i : H →* G) (hi : i.range = S)
    (σ : Representation k H W) (l : W →ₗ[k] V) (hl : Function.Injective l)
    (he : ∀ g w, l (σ g w) = ρ (i g) (l w))
    (hd : Disjoint (invariants (ρ.comp S.subtype)) (Coinvariants.ker (ρ.comp S.subtype))) :
    Disjoint σ.invariants (Coinvariants.ker σ) := by
  have hk : Coinvariants.ker σ ≤ (Coinvariants.ker (ρ.comp S.subtype)).comap l := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g, w⟩, rfl⟩
    have hgi : i g ∈ S := hi ▸ (show i g ∈ i.range from ⟨g, rfl⟩)
    refine Coinvariants.mem_ker_of_eq (ρ := ρ.comp S.subtype) ⟨i g, hgi⟩ (l w) _ ?_
    rw [map_sub, he]
    rfl
  refine Submodule.disjoint_def.mpr fun w hw hw' => hl ?_
  rw [map_zero]
  refine Submodule.disjoint_def.mp hd _ ?_ (hk hw')
  intro g
  change ρ g.val (l w) = l w
  obtain ⟨g', hg'⟩ := (show g.val ∈ i.range from hi.symm ▸ g.property)
  rw [← hg', ← he, show σ g' w = w from hw g']

/-- Compare coinvariants on the dual using a fibre identification for
the original representation, before passing to duals. -/
theorem disjoint_dual_invariants_of_range (S : Subgroup G) (i : H →* G) (hi : i.range = S)
    (σ : Representation k H W) (e : W ≃ₗ[k] V)
    (he : ∀ g w, e (σ g w) = ρ (i g) (e w))
    (hd : Disjoint (invariants (ρ.dual.comp S.subtype))
      (Coinvariants.ker (ρ.dual.comp S.subtype))) :
    Disjoint σ.dual.invariants (Coinvariants.ker σ.dual) := by
  refine disjoint_invariants_of_range ρ.dual S i hi σ.dual e.symm.dualMap.toLinearMap
    e.symm.dualMap.injective ?_ hd
  intro g f
  refine LinearMap.ext fun x => ?_
  obtain ⟨w, rfl⟩ := e.surjective x
  change f (σ g⁻¹ (e.symm (e w))) = f (e.symm (ρ (i g)⁻¹ (e w)))
  rw [e.symm_apply_apply, ← map_inv, ← he, e.symm_apply_apply]

end EtaleCohomology
