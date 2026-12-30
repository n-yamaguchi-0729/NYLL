module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.Kummer.IteratedRadical.ExponentUnit.IntegralClosurePrimeOrUnit

/-!
# Universe-polymorphic exponent units from an etale normalization

This is the universe-polymorphic form of the terminal integral-closure
obstruction: the field containing the generic component need not live in the
same universe as the original base ring.
-/

public section

noncomputable section

namespace EtaleFundamentalGroups.Kummer

open scoped BigOperators

open scoped TensorProduct

universe uA uD uL

/-- Universe-polymorphic terminal obstruction for a formally etale,
faithfully-flat factor of the iterated radical cover. -/
theorem all_exponents_isUnit_of_iteratedRadical_formallyEtaleFactor
    {A : Type uA} [CommRing A] [IsDomain A]
    {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A)
    (hn : ∀ i, 0 < n i)
    (haPrime : ∀ i, Prime (a i))
    (hCharZero : ∀ i, CharZero (A ⧸ Ideal.span {a i})) :
    let B := iteratedRadical A r n a
    ∀ {D : Type uD} [CommRing D] [Algebra B D]
      [Algebra A D] [IsScalarTower A B D]
      [Algebra.FormallyEtale B D] [Module.FaithfullyFlat B D],
      (Localization.awayMap (algebraMap A D)
        (∏ i ∈ (Finset.univ : Finset (Fin r)), a i)).Etale →
      ∀ i, IsUnit (n i : A) := by
  intro B D _ _ _ _ _ _ away
  exact
    all_exponents_isUnit_of_iteratedRadical_formallyEtaleFactor_boundaryAway_primeOrUnit_universe
      n a hn a (fun i => .inl (haPrime i)) (fun i _ => hCharZero i)
      (∏ i, a i) (Associated.refl _) (D := D) away

/-- If the normalization of a positive iterated radical cover in a possibly
larger-universe field is etale, and its composite with the original base is
etale away from the whole boundary, every radical exponent is a unit in the
original base. -/
theorem all_exponents_isUnit_of_iteratedRadical_integralClosure_etale
    {A : Type uA} [CommRing A] [IsDomain A]
    {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A)
    (hn : ∀ i, 0 < n i)
    (haPrime : ∀ i, Prime (a i))
    (hCharZero : ∀ i, CharZero (A ⧸ Ideal.span {a i}))
    {L : Type uL} [Field L]
    [Algebra (iteratedRadical A r n a) L]
    [FaithfulSMul (iteratedRadical A r n a) L]
    (hEtale : Algebra.Etale
      (iteratedRadical A r n a)
      (integralClosure (iteratedRadical A r n a) L))
    (hAway : (Localization.awayMap
      ((algebraMap (iteratedRadical A r n a)
          (integralClosure (iteratedRadical A r n a) L)).comp
        (algebraMap A (iteratedRadical A r n a)))
      (∏ i ∈ (Finset.univ : Finset (Fin r)), a i)).Etale) :
    ∀ i, IsUnit (n i : A) := by
  exact
    all_exponents_isUnit_of_iteratedRadical_integralClosure_etale_boundaryAway_primeOrUnit_universe
      n a hn a (fun i => .inl (haPrime i)) (fun i _ => hCharZero i)
      (∏ i, a i) (Associated.refl _) hEtale hAway

end EtaleFundamentalGroups.Kummer

end
