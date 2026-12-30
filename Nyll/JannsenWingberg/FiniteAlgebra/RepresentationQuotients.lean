/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RepresentationTheory.Intertwining
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Quotient representations and quotients over the group algebra -/

public section

namespace Subrepresentation

open Representation
open scoped MonoidAlgebra

variable {R G V : Type*} [CommRing R] [Monoid G] [AddCommGroup V] [Module R V]
  {ρ : Representation R G V}

/-- Passing to the group algebra identifies a subrepresentation's underlying representation
with the corresponding submodule of the ambient group-algebra module. -/
noncomputable def toRepresentationAsModuleEquiv (S : Subrepresentation ρ) :
    S.toRepresentation.asModule ≃ₗ[R[G]] S.asSubmodule := by
  let i := S.toSubmodule.subtype.intertwiningMap_of_isIntertwiningMap
    S.toRepresentation ρ (fun _ _ => rfl)
  let j := IntertwiningMap.equivLinearMapAsModule S.toRepresentation ρ i
  let f := j.codRestrict S.asSubmodule fun x => (S.toRepresentation.asModuleEquiv x).property
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    apply S.toRepresentation.asModuleEquiv.injective
    apply Subtype.ext
    exact congrArg Subtype.val h
  · intro x
    exact ⟨S.toRepresentation.asModuleEquiv.symm
      ⟨ρ.asModuleEquiv x.val, x.property⟩, rfl⟩

/-- Passing to the group algebra commutes with the quotient by a subrepresentation. -/
noncomputable def quotientAsModuleEquiv (S : Subrepresentation ρ) :
    (ρ.asModule ⧸ S.asSubmodule) ≃ₗ[R[G]] S.quotient.asModule := by
  let q := S.toSubmodule.mkQ.intertwiningMap_of_isIntertwiningMap ρ S.quotient
    (fun g x => (S.quotient_apply_mk g x).symm)
  let f := IntertwiningMap.equivLinearMapAsModule ρ S.quotient q
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨y, hy⟩ := S.toSubmodule.mkQ_surjective (S.quotient.asModuleEquiv x)
    exact ⟨ρ.asModuleEquiv.symm y, hy⟩
  have hk : S.asSubmodule = LinearMap.ker f := by
    ext x
    change ρ.asModuleEquiv x ∈ S.toSubmodule ↔ x ∈ LinearMap.ker f
    rw [LinearMap.mem_ker]
    exact (Submodule.Quotient.mk_eq_zero S.toSubmodule).symm
  exact (Submodule.quotEquivOfEq _ _ hk).trans (f.quotKerEquivOfSurjective hf)

/-- If a subrepresentation of the restricted action is obtained by comapping another
ambient subrepresentation, then the two canonical constructions of the corresponding
successive group-algebra quotient agree. -/
noncomputable def comapQuotientAsModuleEquiv (S T : Subrepresentation ρ)
    (D : Subrepresentation S.toRepresentation)
    (hD : D.toSubmodule = T.toSubmodule.comap S.toSubmodule.subtype) :
    (S.asSubmodule ⧸ T.asSubmodule.comap S.asSubmodule.subtype) ≃ₗ[R[G]] D.quotient.asModule := by
  let e := S.toRepresentationAsModuleEquiv
  have he : (T.asSubmodule.comap S.asSubmodule.subtype).map e.symm.toLinearMap = D.asSubmodule := by
    rw [Submodule.map_equiv_eq_comap_symm]
    ext x
    change ρ.asModuleEquiv (e x).val ∈ T.toSubmodule ↔
      S.toRepresentation.asModuleEquiv x ∈ D.toSubmodule
    rw [hD]
    rfl
  exact (Submodule.Quotient.equiv _ _ e.symm he).trans D.quotientAsModuleEquiv

end Subrepresentation
