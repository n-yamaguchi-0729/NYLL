/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Symmetric.Quotient
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic

/-!
# An open normal subgroup with nonsolvable finite quotient

Use the symmetric group on five letters to witness failure of solvability
at an explicit finite quotient of the absolute Galois group.
-/

@[expose] public section

namespace HilbertianFields

variable {K : Type*} [Field K]

/-- The absolute Galois group of a Hilbertian field admits an open normal
subgroup with finite nonsolvable quotient isomorphic to `S₅`. -/
theorem IsHilbertian.exists_nonsolvable_quotient (hK : IsHilbertian K)
    (Ω : Type*) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] :
    ∃ N : OpenNormalSubgroup Gal(Ω/K),
      Finite (Gal(Ω/K) ⧸ N.toSubgroup) ∧
      ¬ Group.IsSolvable (Gal(Ω/K) ⧸ N.toSubgroup) ∧
      Nonempty ((Gal(Ω/K) ⧸ N.toSubgroup) ≃* Equiv.Perm (Fin 5)) := by
  let : TopologicalSpace (Equiv.Perm (Fin 5)) := ⊥
  have : DiscreteTopology (Equiv.Perm (Fin 5)) := ⟨rfl⟩
  obtain ⟨φ, hφ⟩ := hK.exists_surjective_perm Ω (Fin 5)
  let N := ProCGroups.ProC.OpenNormalSubgroup.ker φ
  let e : (Gal(Ω/K) ⧸ N.toSubgroup) ≃* Equiv.Perm (Fin 5) :=
    QuotientGroup.quotientKerEquivOfSurjective φ.toMonoidHom hφ
  refine ⟨N, Finite.of_injective e e.injective, ?_, ⟨e⟩⟩
  intro h
  exact Equiv.Perm.not_isSolvable_fin_5
    (Group.isSolvable_of_isSolvable_injective (f := e.symm.toMonoidHom) e.symm.injective)

end HilbertianFields
