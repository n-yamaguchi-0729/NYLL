/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Haran.Reduction
public import Nyll.GaloisCohomology.HilbertianFields.Rings.Extension

/-!
# Haran's criterion for Hilbertianity

Fried–Jarden, Corollary 14.2.4. The parameter is chosen in the ground
field while the specialized polynomial must remain irreducible over the
specified finite Galois extension of constants.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial Filter

universe u

variable {K : Type u} [Field K] [Infinite K]

/-- Over a finite extension of constants, the ground-field parameters
preserving generic irreducibility form a member of the Hilbert filter. -/
theorem mem_hilbertFilter_of_bivariate_extension {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] {g : K[X][X]} (hm : g.Monic) (hd : 2 ≤ g.natDegree)
    (hi : Irreducible ((g.map (mapRingHom (algebraMap K L))).map
      (algebraMap L[X] (FractionRing L[X]))))
    (hs : ((g.map (mapRingHom (algebraMap K L))).map
      (algebraMap L[X] (FractionRing L[X]))).Separable) :
    {a : Unit → K | Irreducible (g.map ((algebraMap K L).comp (evalRingHom (a ()))))}
      ∈ hilbertFilter K Unit := by
  let i := algebraMap K L
  let p := g.map (mapRingHom i)
  have hmp : p.Monic := hm.map _
  have hip : Irreducible p := hmp.irreducible_iff_irreducible_map_fraction_map.mpr hi
  have hdp : 2 ≤ p.natDegree := by rw [show p = _ from rfl, hm.natDegree_map]; exact hd
  have he : {a : Unit → L | Irreducible (p.map (evalRingHom (a ())))} ∈
      hilbertFilter L Unit :=
    (hilbertFilter_hasBasis_bivariate L).mem_of_mem (i := p)
      ⟨hmp, hdp, hip, (generic_separable_iff_derivative_ne_zero _ hmp hip).mp hs⟩
  have ht := tendsto_hilbertFilter_of_finiteType (K := K) (L := L) Unit
  refine mem_of_superset (tendsto_def.mp ht _ he) ?_
  intro a ha
  change Irreducible (p.map (evalRingHom (i (a ())))) at ha
  have hc : (evalRingHom (i (a ()))).comp (mapRingHom i) = i.comp (evalRingHom (a ())) :=
    RingHom.ext fun _ => (eval_map ..).trans (eval₂_at_apply ..)
  rw [show p = g.map (mapRingHom i) from rfl, Polynomial.map_map, hc] at ha
  exact ha

/-- **Haran's criterion.** An infinite field is Hilbertian if and only
if each monic absolutely irreducible bivariate equation of degree at
least two which is Galois over `L(T)` for a finite Galois extension `L/K`
has a ground-field specialization irreducible over `L`. -/
theorem isHilbertian_iff_haran :
    IsHilbertian K ↔ ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L]
      [IsGalois K L] (g : K[X][X]), g.Monic → 2 ≤ g.natDegree →
      Irreducible (g.map (mapRingHom (algebraMap K (AlgebraicClosure K)))) →
      IsGaloisPolynomial ((g.map (mapRingHom (algebraMap K L))).map
        (algebraMap L[X] (FractionRing L[X]))) →
      ∃ a : K, Irreducible (g.map ((algebraMap K L).comp (evalRingHom a))) := by
  constructor
  · intro h L _ _ _ _ g hm hd _ hG
    have := isHilbertian_iff_one_parameter.mp h
    obtain ⟨a, ha⟩ := Filter.nonempty_of_mem
      (mem_hilbertFilter_of_bivariate_extension (L := L) hm hd hG.1 hG.2.1)
    exact ⟨a (), ha⟩
  · intro h
    apply isHilbertian_iff_one_parameter.mpr
    apply neBot_iff.mpr
    intro hbot
    obtain ⟨L, hL, alg, hd, hgal, g, hg, hG, ht⟩ :=
      exists_galois_equation_subset (K := K) (t := ∅) (by rw [hbot]; exact Filter.mem_bot)
    obtain ⟨a, ha⟩ := h L g hg.monic hg.degree hg.absolute hG
    exact ht a ha

end HilbertianFields
