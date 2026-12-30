/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.RingHom.Flat

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Localization.FractionRing
public import StacksFrontier.RingTheory.IntegrallyClosed.FaithfullyFlatDescent

/-! # Descent of membership in a local domain -/

@[expose] public section

open scoped nonZeroDivisors

universe u v u' v'

/-- A fraction lies in a local domain when its image lies in the target local
domain of a flat local map. The divisibility condition on its numerator and
denominator descends by faithful flatness. -/
theorem IsLocalRing.mem_range_algebraMap_of_flat_of_isLocalHom
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    [IsDomain R] [IsDomain S] (f : R →+* S) (hf : f.Flat) [IsLocalHom f]
    (K : Type u') (L : Type v') [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    (hcomm : ∀ r : R, algebraMap R L r = algebraMap S L (f r))
    (x : K) (hx : algebraMap K L x ∈ (algebraMap S L).range) :
    x ∈ (algebraMap R K).range := by
  let : Algebra R S := f.toAlgebra
  have : Module.Flat R S := hf
  have : IsLocalHom (algebraMap R S) := by
    rw [RingHom.algebraMap_toAlgebra]
    exact ‹IsLocalHom f›
  have : Module.FaithfullyFlat R S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  obtain ⟨s, hs⟩ := hx
  have hbK : algebraMap R K b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 (nonZeroDivisors.ne_zero hb)
  have hbL : algebraMap K L (algebraMap R K b) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K L).injective).2 hbK
  have hmap (r : R) : algebraMap K L (algebraMap R K r) =
      algebraMap S L (algebraMap R S r) := by
    rw [← IsScalarTower.algebraMap_apply R K L, hcomm r]
    rfl
  rw [map_div₀] at hs
  have hmul := (eq_div_iff hbL).mp hs
  rw [hmap a, hmap b, ← map_mul] at hmul
  have hdiv : algebraMap R S b ∣ algebraMap R S a :=
    ⟨s, (IsFractionRing.injective S L hmul).symm.trans (mul_comm _ _)⟩
  obtain ⟨r, hr⟩ := (Stacks.IntegrallyClosed.FlatDescent.algebraMap_dvd_algebraMap_iff R S).1 hdiv
  refine ⟨r, (eq_div_iff hbK).2 ?_⟩
  rw [hr, map_mul, mul_comm]
