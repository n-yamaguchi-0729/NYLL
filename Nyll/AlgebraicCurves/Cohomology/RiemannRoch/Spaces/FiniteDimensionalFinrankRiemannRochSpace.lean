/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.EllEqDegreeAddOneSubGenusFF
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusFFEqAlgEquiv
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusFFRatFuncEqZeroAlgClosed
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus

/-! # Sections on a genus-zero curve identified with a rational function field -/

public section

namespace AlgebraicCurve

theorem rational_model {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (e : RatFunc k ≃+* F) (he : ∀ c : k, e (algebraMap k (RatFunc k) c) = algebraMap k F c) :
    IsCurveOver k F ∧ Algebra.EssFiniteType k F ∧ genusFF k F = 0 := by
  let f := AlgEquiv.ofCommutes (e := e) he
  let : Algebra (RatFunc k) F := e.toRingHom.toAlgebra
  have : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algHom f.toAlgHom
  have : Module.Finite (RatFunc k) F :=
    Module.Finite.of_surjective (Algebra.linearMap (RatFunc k) F) e.surjective
  let back : F →ₐ[RatFunc k] RatFunc k :=
    { e.symm.toRingHom with commutes' := e.symm_apply_apply }
  have : Algebra.IsSeparable (RatFunc k) F :=
    Algebra.IsSeparable.of_algHom (RatFunc k) (RatFunc k) back
  have : Algebra.EssFiniteType (Polynomial k) (RatFunc k) :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors (Polynomial k))
  have : Algebra.EssFiniteType k (RatFunc k) :=
    Algebra.EssFiniteType.comp k (Polynomial k) (RatFunc k)
  exact ⟨isCurveOver_of_finite_separable_ratFunc k F, Algebra.EssFiniteType.comp k (RatFunc k) F,
    (genusFF_eq_of_algEquiv f).symm.trans (genusFF_ratFunc_eq_zero_of_isAlgClosed k)⟩

theorem finiteDimensional_and_finrank_riemannRochSpace_of_ringEquiv_ratFunc
    {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (e : RatFunc k ≃+* F) (he : ∀ c : k, e (algebraMap k (RatFunc k) c) = algebraMap k F c)
    (E : Divisor k F) :
    FiniteDimensional k ↥(riemannRochSpace E) ∧
      Module.finrank k ↥(riemannRochSpace E) = (E.degree + 1).toNat := by
  obtain ⟨curve, finite, zero⟩ := rational_model e he
  obtain ⟨C, formula⟩ := exists_canonicalDivisor_genusFF_riemannRoch k F
  rw [zero] at formula
  have dim (D : Divisor k F) : ell D = (D.degree + 1).toNat := by
    by_cases h : D.degree < 0
    · rw [ell_eq_zero_of_degree_neg h]
      omega
    have bound := ell_of_canonical_formula formula D (by omega)
    omega
  have : Module.Finite k ↥(LSpace (0 : Divisor k F)) := by
    apply Module.finite_of_finrank_pos
    change 0 < ell (0 : Divisor k F)
    rw [dim, map_zero]
    decide
  exact ⟨finiteDimensional_lSpace E, dim E⟩

end AlgebraicCurve
