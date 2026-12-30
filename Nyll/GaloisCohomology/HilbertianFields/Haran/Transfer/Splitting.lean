/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Haran.Transfer.Primitive
public import Nyll.GaloisCohomology.HilbertianFields.Haran.ParameterField
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-!
# Generic irreducibility from a splitting field

If the root of a monic irreducible family generates a field over
which a second such family splits, the first family controls the
second under every embedding of the parameter ring.
-/

@[expose] public section

namespace HilbertianFields.Haran

open IntermediateField Polynomial

/-- The degree bound and the generic irreducibility test associated
to a splitting over a simple extension of the rational function field.
No separability hypothesis is needed. -/
theorem generic_test_of_splitting {L E : Type*} [Field L] [Field E] [Algebra L E]
    {x z : E} (hx : Transcendental L x)
    {g : L[X][X]} (hm : g.Monic) (hi : Irreducible g)
    (hz : eval₂ (aeval x : L[X] →ₐ[L] E).toRingHom z g = 0)
    {p : L[X][X]} (hp : p.Monic) (hip : Irreducible p)
    (hs : (p.map ((algebraMap L⟮x⟯ L⟮x⟯⟮z⟯).comp
      (aeval (⟨x, mem_adjoin_simple_self L x⟩ : L⟮x⟯) : L[X] →ₐ[L] L⟮x⟯).toRingHom)).Splits) :
    p.natDegree ≤ g.natDegree ∧ ∀ (A : Type*) [Field A] (j : L[X] →+* A),
      Function.Injective j → Irreducible (g.map j) → Irreducible (p.map j) := by
  let F := L⟮x⟯
  let t : F := ⟨x, mem_adjoin_simple_self L x⟩
  let i := (aeval t : L[X] →ₐ[L] F).toRingHom
  let : Algebra L[X] F := i.toAlgebra
  have : IsFractionRing L[X] F := isFractionRing_adjoin_transcendental hx
  have hg : aeval z (g.map i) = 0 := by
    have he : (algebraMap F E).comp i = (aeval x : L[X] →ₐ[L] E).toRingHom :=
      RingHom.ext fun q ↦ (aeval_algebraMap_apply E t q).symm
    rw [aeval_def, eval₂_map, he]
    exact hz
  have hzi : IsIntegral F z := ⟨g.map i, hm.map _, hg⟩
  have : FiniteDimensional F F⟮z⟯ := adjoin.finiteDimensional hzi
  let y : F⟮z⟯ := ⟨z, mem_adjoin_simple_self F z⟩
  have htop : F⟮y⟯ = ⊤ := by
    apply lift_injective F⟮z⟯
    rw [lift_adjoin_simple, lift_top]
  have hy : aeval y (g.map i) = 0 := by
    apply F⟮z⟯.val.injective
    exact (aeval_algHom_apply F⟮z⟯.val y (g.map i)).symm.trans
      (hg.trans (map_zero F⟮z⟯.val).symm)
  have hsp : ((p.map i).map (algebraMap F F⟮z⟯)).Splits := by
    rw [Polynomial.map_map]
    exact hs
  have hi' : Irreducible (p.map i) := hp.irreducible_iff_irreducible_map_fraction_map.mp hip
  obtain ⟨w, hw⟩ := hsp.exists_eval_eq_zero (by
    rw [(hp.map i).degree_map]
    exact (degree_pos_of_irreducible hi').ne')
  rw [eval_map_algebraMap] at hw
  exact generic_test_of_primitive_root hm hi htop hy hp hip hw

end HilbertianFields.Haran
