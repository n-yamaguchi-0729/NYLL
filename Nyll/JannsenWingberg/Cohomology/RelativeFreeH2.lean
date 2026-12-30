/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.H2Vanishing
public import Nyll.JannsenWingberg.Presentation.RelativeFreeLifting

/-! # Continuous degree-two cohomology of the relative free source -/

public section

namespace JannsenWingberg.Model

open ClassFieldTower.Cohomology

/-- Every open subgroup of the relative free source has zero continuous degree-two
cohomology with trivial mod-`p` coefficients. -/
theorem continuousH2_relativeFree_openSubgroup_eq_zero (p : ℕ) [Fact p.Prime]
    (V : OpenSubgroup (RelativeFree p))
    (x : continuousCohomologyZModPLifted p V.toSubgroup 2) : x = 0 :=
  continuousH2_openSubgroup_eq_zero_of_finite_pGroup_lifts p
    (fun f hf hP g => exists_relativeFree_lift_of_finite_pGroup_kernel p f hf hP g) V x

end JannsenWingberg.Model

namespace JannsenWingberg.FiniteExtensionModel

open ClassFieldTower.Cohomology

/-- The relative free source for any positive residue degree and all `n + 1`
wild generators has vanishing degree-two cohomology on every open subgroup,
with the original cyclic coefficient `ZMod (p ^ s)`. -/
theorem continuousH2_primePower_relativeFree_openSubgroup_eq_zero
    (p residueDegree n s : ℕ) [Fact p.Prime] (hf : 0 < residueDegree)
    (V : OpenSubgroup (RelativeFree p residueDegree n))
    (x : continuousCohomologyZModPLifted (p ^ s) V.toSubgroup 2) : x = 0 :=
  continuousH2_primePower_openSubgroup_eq_zero_of_finite_pGroup_lifts p s
    (fun q hq hP u =>
      exists_relativeFree_lift_of_finite_pGroup_kernel p residueDegree n hf q hq hP u) V x

end JannsenWingberg.FiniteExtensionModel
