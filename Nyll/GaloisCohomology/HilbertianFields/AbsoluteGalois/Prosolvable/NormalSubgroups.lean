/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.Prosolvable.Nonsolvability

/-!
# Prosolvable subgroups of an absolute Galois group

Over a Hilbertian field every prosolvable subgroup has trivial normal
core. The same holds for any subgroup admitting a basis of open normal
subgroups with finite solvable quotients, including nonclosed subgroups.
-/

@[expose] public section

namespace HilbertianFields

open IntermediateField ProCGroups.ProC ProCGroups.FiniteGroupClass

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

/-- No nontrivial normal subgroup of the absolute Galois group of
a Hilbertian field lies in a subgroup with a prosolvable basis.
Neither subgroup needs to be closed. -/
theorem IsHilbertian.normal_eq_bot_of_le_prosolvable (hK : IsHilbertian K)
    {N H : Subgroup Gal(Ω/K)} [N.Normal] (hle : N ≤ H)
    (hs : HasOpenNormalBasisInClass solvable H) : N = ⊥ := by
  have he : fixedField N = ⊤ :=
    hK.eq_top_of_prosolvable (fixedField_le hle) (prosolvable_over_fixedField hs)
  apply bot_unique
  rw [← fixingSubgroup_top, ← le_fixedField_iff_le_fixingSubgroup, he]

/-- A subgroup with a prosolvable basis in the absolute Galois group
of a Hilbertian field has trivial normal core. -/
theorem IsHilbertian.normalCore_eq_bot_of_prosolvable (hK : IsHilbertian K)
    {H : Subgroup Gal(Ω/K)} (hs : HasOpenNormalBasisInClass solvable H) :
    H.normalCore = ⊥ :=
  hK.normal_eq_bot_of_le_prosolvable H.normalCore_le hs

/-- A normal subgroup with a prosolvable basis in the absolute Galois
group of a Hilbertian field is trivial. -/
theorem IsHilbertian.normal_eq_bot_of_prosolvable (hK : IsHilbertian K)
    {N : Subgroup Gal(Ω/K)} [N.Normal]
    (hs : HasOpenNormalBasisInClass solvable N) : N = ⊥ :=
  hK.normal_eq_bot_of_le_prosolvable le_rfl hs

end HilbertianFields
