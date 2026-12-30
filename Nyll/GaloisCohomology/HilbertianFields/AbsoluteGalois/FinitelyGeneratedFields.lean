/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.Tamagawa
public import Nyll.GaloisCohomology.HilbertianFields.FunctionFields.FiniteType

/-!
# Arithmetic projections over finitely generated fields of characteristic zero

Hilbertianity of finitely generated fields of characteristic zero makes
the Tamagawa kernel criterion unconditional in this setting. We also
give its exact-sequence form, with the two induced isomorphisms.
-/

@[expose] public section

namespace HilbertianFields

open ProCGroups.FiniteGeneration

variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L] [Field.FG K] [Field.FG L]
  {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

section Kernel

variable (π : G →ₜ* Field.absoluteGaloisGroup K) (hπ : Function.Surjective π)
  (hg : TopologicallyFinitelyGenerated π.toMonoidHom.ker)

include hπ hg

/-- Tamagawa's group-theoretic kernel criterion over any finitely
generated field of characteristic zero. -/
theorem tamagawa_kernel :
    IsGreatest (finitelyGeneratedClosedNormals G) π.toMonoidHom.ker :=
  (isHilbertian_of_fg K).isGreatest_ker π hπ hg

omit hg in
/-- Even a topologically finitely generated normal subgroup that
is not assumed closed lies in the geometric kernel. -/
theorem tamagawa_normal_le_ker {N : Subgroup G} [N.Normal]
    (hN : TopologicallyFinitelyGenerated N) : N ≤ π.toMonoidHom.ker :=
  (isHilbertian_of_fg K).normal_le_ker π hπ hN

/-- A compact total group has its geometric kernel as the largest
small closed normal subgroup as well. -/
theorem tamagawa_small_kernel [CompactSpace G] :
    IsGreatest {N : Subgroup G | N.Normal ∧ IsClosed (N : Set G) ∧
      HasFiniteOpenSubgroupsOfIndex N} π.toMonoidHom.ker := by
  have : CompactSpace π.toMonoidHom.ker :=
    (tamagawa_kernel π hπ hg).1.2.1.isClosedEmbedding_subtypeVal.compactSpace
  exact (isHilbertian_of_fg K).isGreatest_small_ker π hπ
    (hasFiniteOpenSubgroupsOfIndex_of_topologicallyFinitelyGenerated hg)

/-- The geometric kernel is a topologically characteristic subgroup
of the total group. -/
theorem tamagawa_topologicallyCharacteristic :
    π.toMonoidHom.ker.TopologicallyCharacteristic :=
  topologicallyCharacteristic_of_isGreatest (tamagawa_kernel π hπ hg)

/-- Two arithmetic projections of the same total group have the
same kernel whenever both kernels are topologically finitely generated. -/
theorem tamagawa_ker_unique (ρ : G →ₜ* Field.absoluteGaloisGroup L)
    (hρ : Function.Surjective ρ) (hh : TopologicallyFinitelyGenerated ρ.toMonoidHom.ker) :
    π.toMonoidHom.ker = ρ.toMonoidHom.ker :=
  (tamagawa_kernel π hπ hg).unique (tamagawa_kernel ρ hρ hh)

variable (ρ : H →ₜ* Field.absoluteGaloisGroup L) (hρ : Function.Surjective ρ)
  (hh : TopologicallyFinitelyGenerated ρ.toMonoidHom.ker)

include hρ hh

/-- Every isomorphism of the total groups identifies the two kernels.
The isomorphism need not respect the chosen projections a priori. -/
theorem tamagawa_map_ker_eq (e : G ≃ₜ* H) :
    π.toMonoidHom.ker.map e.toMulEquiv.toMonoidHom = ρ.toMonoidHom.ker :=
  map_eq_of_isGreatest e (tamagawa_kernel π hπ hg) (tamagawa_kernel ρ hρ hh)

/-- The isomorphism of the absolute Galois groups induced by an
isomorphism of compact total groups exists and is unique. -/
theorem tamagawa_absolute_equiv [CompactSpace G] (e : G ≃ₜ* H) :
    ∃! φ : Field.absoluteGaloisGroup K ≃ₜ* Field.absoluteGaloisGroup L,
      ∀ x, φ (π x) = ρ (e x) :=
  (isHilbertian_of_fg K).existsUnique_absolute_equiv π hπ hg ρ hρ hh (isHilbertian_of_fg L) e

end Kernel

/-- An isomorphism of total groups in two exact sequences over finitely
generated fields of characteristic zero recovers both the geometric and
arithmetic isomorphisms uniquely. -/
theorem tamagawa_exact_sequence [CompactSpace G]
    {D E : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (i : D →ₜ* G) (π : G →ₜ* Field.absoluteGaloisGroup K)
    (hi : Topology.IsEmbedding i) (hex : Function.MulExact i π)
    (hπ : Function.Surjective π) (hD : TopologicallyFinitelyGenerated D)
    (j : E →ₜ* H) (ρ : H →ₜ* Field.absoluteGaloisGroup L)
    (hj : Topology.IsEmbedding j) (hey : Function.MulExact j ρ)
    (hρ : Function.Surjective ρ) (hE : TopologicallyFinitelyGenerated E)
    (e : G ≃ₜ* H) :
    (∃! φ : D ≃ₜ* E, ∀ x, j (φ x) = e (i x)) ∧
    (∃! ψ : Field.absoluteGaloisGroup K ≃ₜ* Field.absoluteGaloisGroup L,
      ∀ x, ψ (π x) = ρ (e x)) := by
  have hg := finitelyGenerated_ker_of_exact i π hex hD
  have hh := finitelyGenerated_ker_of_exact j ρ hey hE
  refine ⟨existsUnique_equiv_of_map_range_eq i j hi hj e ?_,
    tamagawa_absolute_equiv π hπ hg ρ hρ hh e⟩
  rw [← MonoidHom.mulExact_iff.mp
    (show Function.MulExact i.toMonoidHom π.toMonoidHom from hex),
    ← MonoidHom.mulExact_iff.mp
    (show Function.MulExact j.toMonoidHom ρ.toMonoidHom from hey)]
  exact tamagawa_map_ker_eq π hπ hg ρ hρ hh e

end HilbertianFields
