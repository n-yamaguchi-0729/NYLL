/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.FiniteAlgebra.GraphRelationFromSpan
public import Nyll.JannsenWingberg.FiniteAlgebra.GraphRelationProjectivity
public import Nyll.JannsenWingberg.FiniteAlgebra.PowerExteriorSplit
public import Nyll.JannsenWingberg.FiniteAlgebra.ProjectiveExteriorComplement

/-! # Projectivity after taking the scalar power quotient -/

public section

namespace JannsenWingberg

open scoped MonoidAlgebra TensorProduct

variable {R G S F B : Type*} [CommRing R] [Group G] [Finite G]
  [AddCommGroup S] [Module R S] [Module.Free R S]
  [AddCommGroup F] [Module R F] [Module.Free R F] [AddCommGroup B] [Module R B]

local notation "E[" A "]" => ⋀[R]^2 A

/-- A split first layer and a single relation with a unit scalar wedge coordinate give a
projective kernel of the scalar power projection. The three surviving summands are the
regular power copy, the mixed tensor, and the regular exterior square. -/
theorem projective_scalarKernel_of_powerExteriorRelation
    (ρ : Representation R G S) (σ : Representation R G F) (τ : Representation R G B)
    [Module.Projective R[G] σ.asModule] (h2 : IsUnit (2 : R))
    (θ : ((ρ.prod σ).prod (exteriorSquareRepresentation (ρ.prod σ))).IntertwiningMap τ)
    (hθ : Function.Surjective θ)
    (v : (S × F) × E[S × F]) (hKer : LinearMap.ker θ.toLinearMap = Submodule.span R {v})
    (l : E[S] ≃ₗ[R] R) (u : Rˣ)
    (hUnit : l (exteriorPower.map 2 (LinearMap.fst R S F) v.2) = (u : R))
    (a : τ.IntertwiningMap ρ) (ha : ∀ s f w, a (θ ((s, f), w)) = s) :
    Module.Projective R[G] a.ker.toRepresentation.asModule := by
  obtain ⟨e, hS, hD, _⟩ := exists_powerExteriorSplitEquiv ρ σ
  let f := θ.comp e.symm.toIntertwiningMap
  have hf : Function.Surjective f := hθ.comp e.symm.surjective
  have hfKer : LinearMap.ker f.toLinearMap = Submodule.span R {e v} := by
    ext x
    change θ.toLinearMap (e.symm x) = 0 ↔ x ∈ Submodule.span R {e v}
    rw [← LinearMap.mem_ker, hKer, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rw [← map_smul e, hc, e.apply_symm_apply]
    · rintro ⟨c, hc⟩
      apply Exists.intro c
      apply e.injective
      change e (c • v) = e (e.symm x)
      rw [e.apply_symm_apply]
      exact (map_smul e c v).trans hc
  have hProjection (x : (S × F) × E[S × F]) : a (θ x) = (e x).1 := by
    obtain ⟨⟨s, f₀⟩, w⟩ := x
    rw [ha, hS]
  have hProj (s : S) (d : E[S]) (z : F × (S ⊗[R] F) × E[F]) :
      a (f (s, d, z)) = s := by
    change a (θ (e.symm (s, d, z))) = s
    rw [hProjection, e.apply_symm_apply]
  have hv : v ∈ LinearMap.ker θ.toLinearMap := by
    rw [hKer]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hScalarZero : (e v).1 = 0 := (hProjection v).symm.trans (by
    rw [show θ v = 0 from LinearMap.mem_ker.mp hv, map_zero])
  have hScalarUnit : l (e v).2.1 = (u : R) := by
    obtain ⟨⟨s, f₀⟩, w⟩ := v
    rw [hD]
    exact hUnit
  obtain ⟨k, hk⟩ :=
    exists_graphRelation_of_span f.toLinearMap (e v) hfKer hScalarZero l u hScalarUnit
  let : Module.Projective R[G]
      (σ.prod ((ρ.tprod σ).prod (exteriorSquareRepresentation σ))).asModule :=
    projective_powerExteriorComplement ρ σ h2
  exact projective_graphRelationScalarKernel ρ (exteriorSquareRepresentation ρ) _
    τ f hf k hk a hProj

end JannsenWingberg
