/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.OrdinaryHenselizationQuotient
public import StacksFrontier.RingTheory.Henselian.HenselizationCompletion

/-!
# The completion of the actual ordinary henselization

The actual henselization map induces isomorphisms on all maximal-ideal
power quotients. Stacks identifies the two completions over the original
local ring using the henselization instance for the pointed colimit.
-/

@[expose] public section

noncomputable section

universe u

namespace EtaleFundamentalGroups.StrictHenselian

variable (R : Type u) [CommRing R] [IsLocalRing R]

/-- Flatness lifts the residue-field comparison to all powers, including power zero. -/
def ordinaryHenselizationAdicQuotientEquiv (n : ℕ) :
    R ⧸ IsLocalRing.maximalIdeal R ^ n ≃+*
      ordinaryHenselization R ⧸
        IsLocalRing.maximalIdeal (ordinaryHenselization R) ^ n := by
  let H := ordinaryHenselization R
  have : Module.Flat R H := IsLocalRing.IsHenselization.flat (L := IsLocalRing.ResidueField R)
  have : HenselianLocalRing (R ⧸ IsLocalRing.maximalIdeal R) :=
    inferInstanceAs (HenselianLocalRing (IsLocalRing.ResidueField R))
  have hq := ordinaryHenselization_quotientMap_bijective R (IsLocalRing.maximalIdeal R)
  have hm : (IsLocalRing.maximalIdeal R ^ n).map (algebraMap R H) =
      IsLocalRing.maximalIdeal H ^ n := by
    rw [Ideal.map_pow, IsLocalRing.IsHenselization.map_maximalIdeal
      (R := R) (Rh := H) (L := IsLocalRing.ResidueField R)]
  exact (RingEquiv.ofBijective _ (quotientMap_pow_bijective_of_flat
    (B := H) (IsLocalRing.maximalIdeal R) hq n)).trans (Ideal.quotEquivOfEq hm)

theorem ordinaryHenselizationAdicQuotientEquiv_mk (n : ℕ) (a : R) :
    ordinaryHenselizationAdicQuotientEquiv R n
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ n) a) =
      Ideal.Quotient.mk
        (IsLocalRing.maximalIdeal (ordinaryHenselization R) ^ n)
          (ordinaryHenselizationMap R a) :=
  rfl

end EtaleFundamentalGroups.StrictHenselian
