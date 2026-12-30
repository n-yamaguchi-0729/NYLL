/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Rings.Dimension
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Single.Parameters

/-!
# Polynomial criteria for Hilbertian domains

These forms test the relative property using a single equation, with
all coefficients still allowed in the larger field.
-/

@[expose] public section

namespace HilbertianFields

open Filter Polynomial

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]

/-- The one-equation criterion with no exceptional polynomial for
prescribed integral parameters. -/
theorem isHilbertianOver_iff_single :
    IsHilbertianOver R K ↔
    ∀ p : K[X][X], p.Monic → 2 ≤ p.natDegree → Irreducible p → derivative p ≠ 0 →
      ∃ a : R, Irreducible (p.map (evalRingHom (algebraMap R K a))) := by
  rw [isHilbertianOver_iff_neBot, ← meets_hilbertFilter_iff_single]
  exact ⟨fun h ι _ => comap_neBot_iff.mp (h ι),
    fun h ι _ => comap_neBot_iff.mpr (h ι)⟩

/-- The equivalence between integral specialization and avoidance of
roots holds even for reducible separable polynomials. -/
theorem isHilbertianOver_iff_no_root :
    IsHilbertianOver R K ↔ ∀ (ι : Type) [Finite ι] (p : Polynomial (MvPolynomial ι K))
      (q : MvPolynomial ι K), q ≠ 0 →
      (p.map (algebraMap _ (FractionRing (MvPolynomial ι K)))).Separable →
      (∀ r : FractionRing (MvPolynomial ι K), aeval r p ≠ 0) →
      ∃ a : ι → R, MvPolynomial.eval (algebraMap R K ∘ a) q ≠ 0 ∧
        ∀ b : K, eval₂ (MvPolynomial.eval (algebraMap R K ∘ a)) b p ≠ 0 := by
  refine ⟨fun hK ι _ p q hq hs hn => ?_, isHilbertianOver_of_no_root⟩
  obtain ⟨U, hx⟩ := hK.exists_hilbertPoint ι
  have hq' := (algebraicIndependent_germTuple_iff U _).mp hx.independent q hq
  by_contra! h
  choose! b hb using h
  apply hx.eval₂_ne_zero hs hn (Germ.coeRingHom U.toFilter b)
  rw [eval₂_germTuple]
  exact Germ.coe_eq.mpr (hq'.mono fun j hj => hb j hj)

end HilbertianFields
