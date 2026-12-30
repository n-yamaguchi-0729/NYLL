/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Smooth.IntegralClosure
public import Nyll.EtaleFundamentalGroups.FiniteEtale.GenericFiber.Component
public import Nyll.EtaleFundamentalGroups.Inertia.Localized.NormalCardinality
public import Nyll.SchemeTheory.RingTheory.Ramification.Etale.SquareRamification

/-!
# Inertia cardinality after an arbitrary etale base change

This file treats an etale map which need not be finite.  A surjective
product map selects an actual compositum field.  Smooth base change for
integral closure makes the selected normalization etale over the original
normalization; a prime above the prescribed base prime can therefore be
compared by an etale ramification square.  Galois conjugacy removes the
dependence on which normalization prime occurs as its contraction.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace EtaleFundamentalGroups

universe uA uC uF uKC uL uM

/-- The product map into a field containing compatible copies of `C` and
`L`, regarded as a `C`-algebra homomorphism. -/
noncomputable def etaleBaseChangeProductMap
    {A : Type uA} {C : Type uC} {L : Type uL} {M : Type uM}
    [CommRing A] [CommRing C] [Algebra A C]
    [CommRing L] [Algebra A L]
    [CommRing M] [Algebra A M] [Algebra C M] [Algebra L M]
    [IsScalarTower A C M] [IsScalarTower A L M] :
    C ⊗[A] L →ₐ[C] M :=
  Algebra.TensorProduct.productLeftAlgHom
    (Algebra.ofId C M) (IsScalarTower.toAlgHom A L M)

/-- The canonical map from the old normalization to the normalization in
the selected compositum. -/
noncomputable def integralClosureEtaleBaseChangeHom
    {A : Type uA} {C : Type uC} {L : Type uL} {M : Type uM}
    [CommRing A] [CommRing C] [Algebra A C]
    [CommRing L] [Algebra A L]
    [CommRing M] [Algebra A M] [Algebra C M] [Algebra L M]
    [IsScalarTower A C M] [IsScalarTower A L M] :
    integralClosure A L →+* integralClosure C M :=
  ((algebraMap L M).comp (integralClosure A L).val.toRingHom).codRestrict
    (integralClosure C M) fun x ↦
      ((x.property.map (IsScalarTower.toAlgHom A L M)).tower_top (A := C))

/-- The old normalization acts on the selected normalization through the
literal embedding `L → M`. -/
@[reducible]
noncomputable def integralClosureEtaleBaseChangeAlgebra
    {A : Type uA} {C : Type uC} {L : Type uL} {M : Type uM}
    [CommRing A] [CommRing C] [Algebra A C]
    [CommRing L] [Algebra A L]
    [CommRing M] [Algebra A M] [Algebra C M] [Algebra L M]
    [IsScalarTower A C M] [IsScalarTower A L M] :
    Algebra (integralClosure A L) (integralClosure C M) :=
  integralClosureEtaleBaseChangeHom.toAlgebra

@[simp]
theorem integralClosureEtaleBaseChangeAlgebra_algebraMap_coe
    {A : Type uA} {C : Type uC} {L : Type uL} {M : Type uM}
    [CommRing A] [CommRing C] [Algebra A C]
    [CommRing L] [Algebra A L]
    [CommRing M] [Algebra A M] [Algebra C M] [Algebra L M]
    [IsScalarTower A C M] [IsScalarTower A L M]
    (x : integralClosure A L) :
    letI : Algebra (integralClosure A L) (integralClosure C M) :=
      integralClosureEtaleBaseChangeAlgebra
    ((algebraMap (integralClosure A L) (integralClosure C M) x :
        integralClosure C M) : M) = algebraMap L M x.val := by
  rfl

private theorem etale_of_artinian_component
    {B : Type*} {C : Type*} {G : Type*} {M : Type*} {T : Type*}
    [CommRing B] [CommRing C] [CommRing G] [Algebra C G]
    [IsArtinianRing G] [IsReduced G] [Field M] [Algebra C M]
    [CommRing T] [Algebra C T] [Algebra B T] [Algebra.Etale B T]
    [Algebra B (integralClosure C M)]
    (product : G →ₐ[C] M) (hproduct : Function.Surjective product)
    (compare : T →ₐ[C] integralClosure C G) (hcompare : Function.Bijective compare)
    (hcomm : ∀ b : B, product (compare (algebraMap B T b)).val =
      (algebraMap B (integralClosure C M) b).val) :
    Algebra.Etale B (integralClosure C M) := by
  let D := integralClosure C M
  let componentMap : T →ₐ[B] D :=
    { toRingHom := (product.mapIntegralClosure.comp compare).toRingHom
      commutes' := fun b ↦ Subtype.ext (hcomm b) }
  let m := RingHom.ker product.toRingHom
  let : m.IsMaximal := RingHom.ker_isMaximal_of_surjective product.toRingHom hproduct
  have hsurj : Function.Surjective componentMap := by
    let e : (G ⧸ m) ≃ₐ[C] M := Ideal.quotientKerAlgEquivOfSurjective hproduct
    intro x
    let u := e.mapIntegralClosure.symm x
    obtain ⟨y, hy, hym⟩ := exists_integral_artinianElement_supported_at_component
      (R := C) m u.val u.property
    obtain ⟨z, hz⟩ := hcompare.2 ⟨y, hy⟩
    refine ⟨z, Subtype.ext ?_⟩
    change e (Ideal.Quotient.mk m (compare z).val) = x.val
    rw [hz, hym]
    exact congrArg Subtype.val (e.mapIntegralClosure.apply_symm_apply x)
  let eG : G := artinianSelectedComponentIdempotent m
  have heG : IsIdempotentElem eG :=
    artinianSelectedComponentIdempotent_isIdempotentElem m
  have heG_integral : IsIntegral C eG := by
    refine ⟨Polynomial.X * (Polynomial.X - Polynomial.C 1),
      Polynomial.monic_X.mul (Polynomial.monic_X_sub_C 1), ?_⟩
    change Polynomial.aeval eG
      (Polynomial.X * (Polynomial.X - Polynomial.C 1)) = 0
    rw [map_mul, Polynomial.aeval_X, map_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, map_one]
    rw [mul_sub, mul_one, heG.eq, sub_self]
  obtain ⟨eT, heT_image⟩ := hcompare.2 ⟨eG, heG_integral⟩
  have heT : IsIdempotentElem eT := by
    apply hcompare.1
    rw [map_mul, heT_image]
    exact Subtype.ext heG.eq
  have hzero (z : T) : componentMap z = 0 ↔ eT * z = 0 := by
    calc
      componentMap z = 0 ↔ product (compare z).val = 0 := Subtype.ext_iff
      _ ↔ Ideal.Quotient.mk m (compare z).val = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem (I := m) (a := (compare z).val)).symm
      _ ↔ eG * (compare z).val = 0 :=
        (artinianSelectedComponentIdempotent_mul_eq_zero_iff m _).symm
      _ ↔ compare (eT * z) = compare 0 := by
        rw [map_mul, map_zero, heT_image]
        rw [Subtype.ext_iff]
        rfl
      _ ↔ eT * z = 0 := hcompare.1.eq_iff
  let : Algebra T D := componentMap.toAlgebra
  let : IsScalarTower B T D := IsScalarTower.of_algHom componentMap
  let : IsLocalization.Away eT D :=
    IsLocalization.away_of_isIdempotentElem_of_mul heT (fun x y ↦ by
      change componentMap x = componentMap y ↔ eT * x = eT * y
      rw [← sub_eq_zero, ← map_sub, hzero, mul_sub, sub_eq_zero]) hsurj
  let : Algebra.Etale T D := Algebra.Etale.of_isLocalizationAway eT
  exact Algebra.Etale.comp B T D

/-- Smooth integral closure identifies the normalization in a selected
compositum component with an idempotent etale factor of the tensor product
of the two normalizations.  In particular, the selected normalization is
etale over the old normalization even when `C / A` is not finite. -/
theorem integralClosure_etale_of_etaleBaseChangeProductMap_surjective
    {A : Type uA} {C : Type uC} {L : Type uL} {M : Type uM}
    [CommRing A] [CommRing C] [Algebra A C] [Algebra.Etale A C]
    [Field L] [Algebra A L]
    [Field M] [Algebra A M] [Algebra C M] [Algebra L M]
    [IsScalarTower A C M] [IsScalarTower A L M]
    (hproduct : Function.Surjective
      (etaleBaseChangeProductMap (A := A) (C := C) (L := L) (M := M))) :
    letI : Algebra (integralClosure A L) (integralClosure C M) :=
      integralClosureEtaleBaseChangeAlgebra
    Algebra.Etale (integralClosure A L) (integralClosure C M) := by
  let B := integralClosure A L
  let G := C ⊗[A] L
  let T := C ⊗[A] B
  let D := integralClosure C M
  let product : G →ₐ[C] M :=
    etaleBaseChangeProductMap (A := A) (C := C) (L := L) (M := M)
  let : Algebra L G := Algebra.TensorProduct.rightAlgebra
  let : Algebra.Etale L G := Algebra.Etale.of_equiv (Algebra.TensorProduct.commRight A L C)
  let : Module.Finite L G :=
    Algebra.FormallyUnramified.finite_of_free L G
  let : IsArtinianRing G := isArtinian_of_tower L inferInstance
  let : IsReduced G :=
    Algebra.FormallyUnramified.isReduced_of_field L G
  let : Algebra B D := integralClosureEtaleBaseChangeAlgebra
  let : Algebra B T := Algebra.TensorProduct.rightAlgebra
  let : Algebra.Etale B T := Algebra.Etale.of_equiv (Algebra.TensorProduct.commRight A B C)
  refine etale_of_artinian_component (B := B) (T := T) product hproduct
    (TensorProduct.toIntegralClosure A C L)
    (TensorProduct.toIntegralClosure_bijective_of_smooth (R := A) (S := C) (B := L)) ?_
  intro b
  change product (1 ⊗ₜ[A] (b.val : L)) = algebraMap L M b.val
  change algebraMap C M 1 * algebraMap L M b.val = algebraMap L M b.val
  rw [map_one, one_mul]

end EtaleFundamentalGroups

end
