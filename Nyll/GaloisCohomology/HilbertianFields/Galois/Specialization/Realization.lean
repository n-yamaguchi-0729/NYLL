/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Specialization.Denominators

/-!
# Specializing a finite Galois extension

Choose a primitive element, clear the denominators of its minimal
polynomial and specialize. The resulting irreducible polynomial has
degree equal to the order of the generic Galois group and the same
Galois group. In particular, a finite group realizable over a rational
function field over a Hilbertian field is realizable over the base.
-/

@[expose] public section

namespace HilbertianFields

open Filter Polynomial IntermediateField

variable {K : Type*} [Field K]

private theorem splittingField_of_primitive {F E : Type*} [Field F] [Field E]
    [Algebra F E] [IsGalois F E] {x : E} (hx : adjoin F {x} = ⊤) :
    IsSplittingField F E (minpoly F x) := by
  refine isSplittingField_iff_intermediateField.mpr ⟨IsGalois.splits F x, ?_⟩
  exact top_unique (hx.ge.trans (adjoin.mono _ _ _ (Set.singleton_subset_iff.mpr
    (mem_rootSet.mpr ⟨minpoly.ne_zero (IsGalois.integral F x), minpoly.aeval _ _⟩))))

/-- A finite Galois extension of the rational function field admits an
integral polynomial model whose specializations on a Hilbert set are
separable irreducibles with the prescribed degree and Galois group. -/
theorem exists_polynomial_galois_specialization (K ι E : Type*) [Field K] [Field E]
    [Algebra (FractionRing (MvPolynomial ι K)) E]
    [FiniteDimensional (FractionRing (MvPolynomial ι K)) E]
    [IsGalois (FractionRing (MvPolynomial ι K)) E] :
    ∃ p : Polynomial (MvPolynomial ι K), ∀ᶠ a in hilbertFilter K ι,
      let q := p.map (MvPolynomial.eval a)
      Irreducible q ∧ q.Separable ∧
        q.natDegree = Module.finrank (FractionRing (MvPolynomial ι K)) E ∧
          Nonempty (Gal(E/FractionRing (MvPolynomial ι K)) ≃* q.Gal) := by
  classical
  let F := FractionRing (MvPolynomial ι K)
  obtain ⟨x, hx⟩ := Field.exists_primitive_element F E
  let f := minpoly F x
  have hi : Irreducible f := minpoly.irreducible (IsGalois.integral F x)
  have hs : f.Separable := IsGalois.separable F x
  have : IsSplittingField F E f := splittingField_of_primitive hx
  let e : Gal(E/F) ≃* f.Gal := (IsSplittingField.algEquiv E f).autCongr
  let p := IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial ι K)) f
  obtain ⟨c, hc, he⟩ := map_integerNormalization f
  have hset : hilbertSet {p} 1 ∈ hilbertFilter K ι := by
    apply hilbertSet_mem_hilbertFilter one_ne_zero
    intro r hr
    obtain rfl := Finset.mem_singleton.mp hr
    rw [show p.map (algebraMap _ F) = C c * f from he]
    have hu := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
    exact ⟨irreducible_mul_iff.mpr (.inr ⟨hi, hu⟩), Separable.unit_mul hu hs⟩
  refine ⟨p, ?_⟩
  filter_upwards [hset, eventually_sameGaloisAction_integerNormalization hs] with a ha hb
  obtain ⟨d⟩ := hb.2.2.nonempty_mulEquiv
  exact ⟨ha.2 p (Finset.mem_singleton_self _), hb.2.1,
    hb.1.trans ((Field.primitive_element_iff_minpoly_natDegree_eq F x).mp hx), ⟨e.trans d⟩⟩

/-- A finite Galois group over a rational function field over a Hilbertian
field occurs over the ground field. The realization can be taken inside
any chosen separably closed overfield. -/
theorem IsHilbertian.exists_galoisExtension (hK : IsHilbertian K)
    (ι : Type) [Finite ι] (E : Type*) [Field E] [Algebra (FractionRing (MvPolynomial ι K)) E]
    [FiniteDimensional (FractionRing (MvPolynomial ι K)) E]
    [IsGalois (FractionRing (MvPolynomial ι K)) E]
    (Ω : Type*) [Field Ω] [Algebra K Ω] [IsSepClosed Ω] :
    ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧ IsGalois K L ∧
      Nonempty (Gal(E/FractionRing (MvPolynomial ι K)) ≃* Gal(L/K)) := by
  have := isHilbertian_iff_neBot.mp hK ι
  obtain ⟨p, hp⟩ := exists_polynomial_galois_specialization K ι E
  obtain ⟨a, _, hs, _, ⟨e⟩⟩ := hp.exists
  let q := p.map (MvPolynomial.eval a)
  let L := adjoin K (q.rootSet Ω)
  have : IsSplittingField K L q :=
    adjoin_rootSet_isSplittingField (IsSepClosed.splits_codomain q hs)
  exact ⟨L, IsSplittingField.finiteDimensional L q, IsGalois.of_separable_splitting_field hs,
    ⟨e.trans (IsSplittingField.algEquiv L q).autCongr.symm⟩⟩

end HilbertianFields
