/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Nyll.AlgebraicCurves.Models.Divisors.StalkModulusComparison
public import Nyll.AlgebraicCurves.Places.Basic

/-! # The same horizontal section parameter after scalar extension -/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace EtaleFundamentalGroups.Kummer

universe u

section ScalarChart

variable {R A L : Type u} [CommRing R] [CommRing A] [CommRing L]
  [Algebra R A] [Algebra R L]

/-- The section on the actual scalar-extended affine chart. -/
def scalarExtendedSection (σ : A →ₐ[R] R) : L ⊗[R] A →ₐ[R] L :=
  (Algebra.TensorProduct.rid R R L).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id R L) σ)

/-- The specified relative coordinate cuts out the point of the section in
every scalar fibre, including in positive residue characteristic. -/
theorem ker_scalarExtendedSection (σ : A →ₐ[R] R) (t : A)
    (ht : RingHom.ker σ.toRingHom = Ideal.span {t}) :
    RingHom.ker (scalarExtendedSection (L := L) σ).toRingHom =
      Ideal.span {(1 : L) ⊗ₜ[R] t} := by
  have hσ : Function.Surjective σ := fun r => ⟨algebraMap R A r, σ.commutes r⟩
  let e : L ⊗[R] R ≃+* L := (Algebra.TensorProduct.rid R R L).toRingEquiv
  let g : L ⊗[R] A →+* L ⊗[R] R := (Algebra.TensorProduct.map (AlgHom.id R L) σ).toRingHom
  let i : A →ₐ[R] L ⊗[R] A := Algebra.TensorProduct.includeRight
  have hg : RingHom.ker g = (RingHom.ker σ.toRingHom).map i.toRingHom :=
    Algebra.TensorProduct.lTensor_ker (A := L) σ hσ
  change RingHom.ker (e.toRingHom.comp g) = _
  rw [RingHom.ker_comp_of_injective g (f := e.toRingHom) e.injective]
  rw [hg, ht, Ideal.map_span, Set.image_singleton]
  exact congrArg (fun b : L ⊗[R] A => Ideal.span {b})
    (Algebra.TensorProduct.includeRight_apply t)

/-- Localizing the actual scalar-extended chart at the section carries
that same relative coordinate to a generator of the maximal ideal. -/
theorem span_scalarExtendedSection_atPrime [IsDomain L]
    (σ : A →ₐ[R] R) (t : A) (ht : RingHom.ker σ.toRingHom = Ideal.span {t})
    (S : Type u) [CommRing S] [IsLocalRing S] [Algebra (L ⊗[R] A) S] :
    let P := RingHom.ker (scalarExtendedSection (L := L) σ).toRingHom
    let : P.IsPrime := RingHom.ker_isPrime (scalarExtendedSection (L := L) σ).toRingHom
    ∀ [IsLocalization.AtPrime S P],
      Ideal.span {algebraMap (L ⊗[R] A) S ((1 : L) ⊗ₜ[R] t)} =
        IsLocalRing.maximalIdeal S := by
  intro P hP hloc
  have hker : P = Ideal.span {(1 : L) ⊗ₜ[R] t} := ker_scalarExtendedSection σ t ht
  calc
    Ideal.span {algebraMap (L ⊗[R] A) S ((1 : L) ⊗ₜ[R] t)} =
        P.map (algebraMap (L ⊗[R] A) S) := by
      rw [hker, Ideal.map_span, Set.image_singleton]
    _ = IsLocalRing.maximalIdeal S := IsLocalization.AtPrime.map_eq_maximalIdeal P S

end ScalarChart

/-- The local Kummer equation with a horizontal coordinate has the same
integer exponent in every scalar fibre. The unit multiplier is the image
of the given unit of the original affine chart. -/
theorem ord_scalarExtendedSection_unit_mul_zpow
    {R A L : Type u} [CommRing R] [CommRing A] [Field L] [Algebra R A] [Algebra R L]
    {F : Type u} [Field F] [Algebra L F] (v : AlgebraicCurve.Place L F)
    [Algebra (L ⊗[R] A) v.toValuationSubring]
    (σ : A →ₐ[R] R) (t : A) (ht : RingHom.ker σ.toRingHom = Ideal.span {t})
    (b : Aˣ) (d : ℤ) :
    let P := RingHom.ker (scalarExtendedSection (L := L) σ).toRingHom
    let : P.IsPrime := RingHom.ker_isPrime (scalarExtendedSection (L := L) σ).toRingHom
    ∀ [IsLocalization.AtPrime v.toValuationSubring P],
      let α := algebraMap (L ⊗[R] A) v.toValuationSubring
      let i : A →ₐ[R] L ⊗[R] A := Algebra.TensorProduct.includeRight
      let π := α ((1 : L) ⊗ₜ[R] t)
      let b' := Units.map (α.comp i.toRingHom).toMonoidHom b
      v.ord (((b' : v.toValuationSubring) : F) * (π : F) ^ d) = d := by
  intro P hP hloc α i π b'
  have hspan : Ideal.span {π} = IsLocalRing.maximalIdeal v.toValuationSubring :=
    span_scalarExtendedSection_atPrime (L := L) σ t ht v.toValuationSubring
  have hπ : Irreducible π :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mpr hspan.symm
  exact v.ord_unit_smul_zpow b' hπ d

end EtaleFundamentalGroups.Kummer

namespace AlgebraicCurve.CurveModel

universe u v

open AlgebraicGeometry

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- In an actual geometric fibre a section coordinate whose germ generates
the scheme maximal ideal has normalized divisor order one. -/
theorem ord_germ_eq_one_of_span_maximalIdeal
    {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F]
    (M : CurveModel K F) (x : closedPoints M.C)
    (a : M.C.presheaf.stalk x.val)
    (ha : Ideal.span {a} = IsLocalRing.maximalIdeal (M.C.presheaf.stalk x.val)) :
    (M.placeOfPoint x).ord
      (M.ffEquiv.symm (algebraMap (M.C.presheaf.stalk x.val) M.C.functionField a)) = 1 := by
  let e := M.stalkValuationEquiv x
  have h := congrArg (Ideal.map e.toRingHom) ha
  rw [Ideal.map_span, Set.image_singleton] at h
  have h' : Ideal.span {e a} = IsLocalRing.maximalIdeal (M.placeOfPoint x).toValuationSubring :=
    h.trans (M.stalkValuationEquiv_map_maximalIdeal x)
  rw [← M.stalkValuationEquiv_coe x a]
  apply (M.placeOfPoint x).ord_coe_irreducible
  exact (IsDiscreteValuationRing.irreducible_iff_uniformizer (e a)).mpr h'.symm

end AlgebraicCurve.CurveModel
