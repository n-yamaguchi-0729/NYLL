/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.Prosolvable.NormalSubgroups
import Nyll.ProCGroups.Completion.DenseQuotients

/-!
# Recognizing a prosolvable kernel

For a dense homomorphism to the absolute Galois group of a Hilbertian
field, a prosolvable kernel can be recovered intrinsically from the
source as its largest normal subgroup with a prosolvable basis.
-/

@[expose] public section

namespace HilbertianFields

open ProCGroups ProCGroups.ProC ProCGroups.FiniteGroupClass

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {G : Type*} [Group G] [TopologicalSpace G]

/-- A dense continuous homomorphism into the absolute Galois group of
a Hilbertian field kills every normal subgroup contained in a subgroup
with a prosolvable basis. -/
theorem IsHilbertian.le_ker_of_le_prosolvable (hK : IsHilbertian K)
    (π : G →ₜ* Gal(Ω/K)) (hπ : DenseRange π) {N H : Subgroup G} [N.Normal]
    (hle : N ≤ H) (hs : HasOpenNormalBasisInClass solvable H) : N ≤ π.toMonoidHom.ker := by
  have : (N.map π.toMonoidHom).topologicalClosure.Normal :=
    Completion.normal_closure_map π.toMonoidHom hπ N
  have he := hK.normal_eq_bot_of_le_prosolvable
    (Subgroup.topologicalClosure_mono (Subgroup.map_mono hle)) (prosolvable_closure_map π hs)
  intro x hx
  exact Subgroup.mem_bot.mp (he.le ((N.map π.toMonoidHom).le_topologicalClosure ⟨x, hx, rfl⟩))

/-- A continuous homomorphism with dense image in the absolute Galois
group of a Hilbertian field and prosolvable kernel singles out the largest
normal subgroup of the source having a prosolvable basis. -/
theorem IsHilbertian.isGreatest_ker_of_prosolvable (hK : IsHilbertian K)
    (π : G →ₜ* Gal(Ω/K)) (hπ : DenseRange π)
    (hs : HasOpenNormalBasisInClass solvable π.toMonoidHom.ker) :
    IsGreatest {N : Subgroup G | N.Normal ∧ HasOpenNormalBasisInClass solvable N}
      π.toMonoidHom.ker := by
  refine ⟨⟨inferInstance, hs⟩, ?_⟩
  intro N hN
  have : N.Normal := hN.1
  exact hK.le_ker_of_le_prosolvable π hπ le_rfl hN.2

end HilbertianFields
