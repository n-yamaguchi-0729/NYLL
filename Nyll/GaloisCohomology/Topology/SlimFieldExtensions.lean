/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteStepSolvableQuotients.SlimEquivalence
public import Nyll.GaloisCohomology.Topology.FiniteExtensionGalois
public import Nyll.GaloisCohomology.Kummer.Concrete.GaloisClosureConjugation

/-!
# Slimness and centers under finite field extension

Slimness is preserved by continuous group isomorphisms. A finite extension
of a field with slim absolute Galois group has center-free absolute Galois
group.
-/

@[expose] public section

namespace AbFaithfulness

open ProCGroups.FiniteStepSolvableQuotients

universe u v

/-- Slimness of the lower absolute Galois group makes the upper absolute
Galois group center-free for every finite extension. -/
theorem center_eq_bot_absoluteGaloisGroup_of_finiteExtension_of_isSlim
    {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E]
    (hK : IsSlim Gal(AlgebraicClosure K/K)) :
    Subgroup.center Gal(AlgebraicClosure E/E) = ⊥ := by
  let U := GaloisCohomology.finiteExtensionGaloisOpenSubgroup K E (AlgebraicClosure E)
  have hΩ : IsSlim Gal(AlgebraicClosure E/K) :=
    isSlim_of_continuousMulEquiv
      (KummerTheory.absoluteGaloisClosureEquiv K (AlgebraicClosure E)).symm hK
  let e := GaloisCohomology.finiteExtensionGaloisOpenSubgroupEquiv K E
    (AlgebraicClosure E)
  have hU := openSubgroup_center_eq_bot_of_isSlim hΩ U
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro z hz
  have hez : e z ∈ Subgroup.center (U : Subgroup Gal(AlgebraicClosure E/K)) := by
    rw [← Subgroup.map_center_eq e.toMulEquiv]
    exact ⟨z, hz, rfl⟩
  have hone : e z = 1 := Subgroup.mem_bot.mp (hU ▸ hez)
  exact e.injective (hone.trans e.map_one.symm)

end AbFaithfulness
