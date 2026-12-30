/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Specialization.HilbertFilter
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Obstructions

/-!
# Specializing polynomials with rational function coefficients

Clear denominators before specializing. Multiplication by a nonzero
scalar preserves the permutation group on the generic roots, so the
comparison applies directly to the original polynomial over `K(T)`.
-/

@[expose] public section

namespace HilbertianFields

open Filter Polynomial

variable {F L K ι : Type*} [Field F] [Field L] [Field K]

/-- Compose two identifications of Galois actions. -/
theorem SameGaloisAction.trans {p : F[X]} {q : L[X]} {r : K[X]}
    (h : SameGaloisAction p q) (h' : SameGaloisAction q r) : SameGaloisAction p r := by
  obtain ⟨e, a, ha⟩ := h
  obtain ⟨e', b, hb⟩ := h'
  refine ⟨e.trans e', a.trans b, fun σ x ↦ ?_⟩
  exact (congrArg b (ha σ x)).trans (hb (e σ) (a x))

/-- Multiplication by a nonzero scalar preserves the Galois action on
the roots of a separable polynomial. -/
theorem sameGaloisAction_C_mul {p : F[X]} (hp : p.Separable) {c : F} (hc : c ≠ 0) :
    SameGaloisAction p (C c * p) := by
  have hq := mul_ne_zero (C_ne_zero.mpr hc) hp.ne_zero
  have hr (x : p.rootSet p.SplittingField) : aeval x.val (C c * p) = 0 := by
    rw [map_mul, (mem_rootSet.mp x.property).2, mul_zero]
  exact (sameGaloisAction_of_representatives hp hq (natDegree_C_mul hc).le
    Subtype.val Subtype.val_injective hr (fun σ ↦ ⟨σ, fun _ ↦ rfl⟩)
      (fun σ ↦ ⟨σ, fun _ ↦ rfl⟩)).2.2

/-- A separable polynomial over the rational function field has
specializations with the same Galois action after clearing denominators. -/
theorem eventually_sameGaloisAction_integerNormalization
    {p : (FractionRing (MvPolynomial ι K))[X]} (hp : p.Separable) :
    let f := IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial ι K)) p
    ∀ᶠ a in hilbertFilter K ι, (f.map (MvPolynomial.eval a)).natDegree = p.natDegree ∧
      (f.map (MvPolynomial.eval a)).Separable ∧
        SameGaloisAction p (f.map (MvPolynomial.eval a)) := by
  intro f
  let i := algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))
  obtain ⟨c, hc, he⟩ := map_integerNormalization p
  change f.map i = C c * p at he
  have hs : (f.map i).Separable := by
    rw [he]
    exact Separable.unit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)) hp
  have hdeg : f.natDegree = p.natDegree := by
    have hi : Function.Injective i := IsFractionRing.injective _ _
    rw [← natDegree_map_eq_of_injective hi f, he, natDegree_C_mul hc]
  have hgen : SameGaloisAction p (f.map i) := he.symm ▸ sameGaloisAction_C_mul hp hc
  filter_upwards [eventually_sameGaloisAction hs] with a ha
  exact ⟨ha.1.trans hdeg, ha.2.1, hgen.trans ha.2.2⟩

end HilbertianFields
