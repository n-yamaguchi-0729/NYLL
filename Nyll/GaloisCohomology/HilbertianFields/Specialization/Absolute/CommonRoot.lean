/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.FieldTheory.Minpoly.Field

/-!
# A degree test from a common root

Over an integrally closed domain, a monic irreducible equation in a
field containing the domain has the smallest possible degree among
nonzero equations for any of its roots.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial

/-- An equation sharing a root with a monic irreducible polynomial
over an integrally closed domain cannot have smaller degree. -/
theorem natDegree_le_of_common_root {R E : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field E] {f : R →+* E} (hf : Function.Injective f)
    {p q : R[X]} (hm : p.Monic) (hi : Irreducible p) (hq : q ≠ 0)
    {b : E} (hp : eval₂ f b p = 0) (hr : eval₂ f b q = 0) :
    p.natDegree ≤ q.natDegree := by
  let i := algebraMap R (FractionRing R)
  let j := IsFractionRing.lift (K := FractionRing R) hf
  let : Algebra (FractionRing R) E := j.toAlgebra
  have he (r : R[X]) : aeval b (r.map i) = eval₂ f b r := by
    have hij : (algebraMap (FractionRing R) E).comp i = f :=
      RingHom.ext fun a ↦ IsFractionRing.lift_algebraMap (K := FractionRing R) hf a
    rw [aeval_def, eval₂_map, hij]
  have hi' : Irreducible (p.map i) := hm.irreducible_iff_irreducible_map_fraction_map.mp hi
  have hd : p.map i ∣ q.map i :=
    (hi'.dvd_iff_aeval_eq_zero ((he p).trans hp)).mp ((he q).trans hr)
  have hinj : Function.Injective i := IsFractionRing.injective R (FractionRing R)
  have hle := natDegree_le_of_dvd hd ((Polynomial.map_ne_zero_iff hinj).mpr hq)
  rwa [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj] at hle

end HilbertianFields
