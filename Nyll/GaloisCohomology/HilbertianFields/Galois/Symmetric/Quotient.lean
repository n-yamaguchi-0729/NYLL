/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Symmetric.Realization
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.GroupTheory.Solvable

/-!
# Symmetric quotients of absolute Galois groups

Restrict automorphisms of a separable closure to the finite Galois
realizations of symmetric groups. In degree five this gives a finite
nonsolvable quotient.
-/

@[expose] public section

namespace HilbertianFields

variable {K : Type*} [Field K]

/-- A Hilbertian field admits a finite nonsolvable Galois extension
inside any separably closed overfield. -/
theorem IsHilbertian.exists_nonsolvable_galoisExtension (hK : IsHilbertian K)
    (Ω : Type*) [Field Ω] [Algebra K Ω] [IsSepClosed Ω] :
    ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧ IsGalois K L ∧
      ¬ Group.IsSolvable Gal(L/K) := by
  obtain ⟨L, hL, hG, ⟨e⟩⟩ := hK.exists_symmetric_galoisExtension Ω (Fin 5)
  exact ⟨L, hL, hG, fun _ ↦ Equiv.Perm.not_isSolvable_fin_5
    (Group.isSolvable_of_isSolvable_injective (f := e.symm.toMonoidHom) e.symm.injective)⟩

/-- Every finite symmetric group is a continuous quotient of the
absolute Galois group of a Hilbertian field. -/
theorem IsHilbertian.exists_surjective_perm (hK : IsHilbertian K)
    (Ω : Type*) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
    (ι : Type*) [Finite ι] [TopologicalSpace (Equiv.Perm ι)] :
    ∃ φ : Gal(Ω/K) →ₜ* Equiv.Perm ι, Function.Surjective φ := by
  have : IsSepClosed Ω := IsSepClosure.sep_closed K
  obtain ⟨L, hL, hG, ⟨e⟩⟩ := hK.exists_symmetric_galoisExtension Ω ι
  let ρ : Gal(Ω/K) →ₜ* Gal(L/K) :=
    ⟨AlgEquiv.restrictNormalHom L, InfiniteGalois.restrictNormalHom_continuous L⟩
  let f : Gal(L/K) →ₜ* Equiv.Perm ι := ⟨e.toMonoidHom, continuous_of_discreteTopology⟩
  exact ⟨f.comp ρ, e.surjective.comp (AlgEquiv.restrictNormalHom_surjective Ω)⟩

end HilbertianFields
