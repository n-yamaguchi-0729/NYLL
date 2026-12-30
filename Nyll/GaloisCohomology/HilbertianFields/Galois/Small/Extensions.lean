/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Small.HilbertPoint
public import Mathlib.FieldTheory.Galois.Profinite

/-!
# Hilbertianity of small extensions

The Hilbert point attached to a Hilbertian base field works unchanged
over every intermediate field of a small Galois extension. This includes
extensions with a topologically finitely generated Galois group.
-/

@[expose] public section

namespace HilbertianFields

open Filter ProCGroups.FiniteGeneration

universe u v w

variable {K : Type u} [Field K]

/-- Every subextension of a small Galois extension of a Hilbertian
field is Hilbertian. -/
theorem IsHilbertian.subextension_of_small (hK : IsHilbertian K)
    (E : Type v) (L : Type w) [Field E] [Field L] [Algebra K E] [Algebra K L] [Algebra E L]
    [IsScalarTower K E L] [IsGalois K L] (h : HasFiniteOpenSubgroupsOfIndex Gal(L/K)) :
    IsHilbertian E := by
  apply isHilbertian_of_exists_hilbertPoint.{v, u}
  intro ι _
  obtain ⟨D, hx⟩ := hK.exists_hilbertPoint ι
  have hE := hx.subextension_of_small E L h
  rw [germMap_tuple] at hE
  exact ⟨_, D, _, hE⟩

/-- A Galois extension of a Hilbertian field with small Galois group
is Hilbertian. See Fried–Jarden, Proposition 19.2.1. -/
theorem IsHilbertian.small_extension (hK : IsHilbertian K)
    (L : Type v) [Field L] [Algebra K L] [IsGalois K L]
    (h : HasFiniteOpenSubgroupsOfIndex Gal(L/K)) : IsHilbertian L :=
  hK.subextension_of_small L L h

/-- Every subextension of a Galois extension of a Hilbertian field
with topologically finitely generated Galois group is Hilbertian. -/
theorem IsHilbertian.subextension_of_finitelyGenerated (hK : IsHilbertian K)
    (E : Type v) (L : Type w) [Field E] [Field L] [Algebra K E] [Algebra K L] [Algebra E L]
    [IsScalarTower K E L] [IsGalois K L] (h : TopologicallyFinitelyGenerated Gal(L/K)) :
    IsHilbertian E :=
  hK.subextension_of_small E L
    (hasFiniteOpenSubgroupsOfIndex_of_topologicallyFinitelyGenerated h)

/-- A Galois extension of a Hilbertian field with topologically
finitely generated Galois group is Hilbertian. -/
theorem IsHilbertian.extension_of_finitelyGenerated (hK : IsHilbertian K)
    (L : Type v) [Field L] [Algebra K L] [IsGalois K L]
    (h : TopologicallyFinitelyGenerated Gal(L/K)) : IsHilbertian L :=
  hK.subextension_of_finitelyGenerated L L h

end HilbertianFields
