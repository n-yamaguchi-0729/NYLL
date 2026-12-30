/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.Completions.GenericTensorTower.ChosenFactorCompositum
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# A field prefix embedded in a common ambient compositum

An embedding of a finite Galois prefix field `M/K` into a field `P` which
also contains a field extension `F/K` determines one literal component of
`F tensor[K] M`.  This file exposes that component and its embedding back
into `P`, retaining both tensor coordinates.  It is the noetherian-free
field-level junction used before a completed chosen factor is passed to the
finite residue-lift compositum construction.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace EtaleFundamentalGroups.Kummer

universe u

/-- Pull back a maximal ideal together with its certificate before specializing
the two rings to concrete tensor products. -/
abbrev fieldPrefixMaximalComap {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal S) (hI : I.IsMaximal) :
    {J : Ideal R // J.IsMaximal} :=
  ⟨I.comap e.toRingHom, @Ideal.comap_isMaximal_of_equiv R S _ _ e I hI⟩

/-- A concrete prefix embedding selects the literal base-change component
inside the same ambient field.

The ideal is the pullback of the kernel of the actual-compositum product
map.  The returned map is therefore injective and its left and right
coordinate formulas are definitional consequences of that product map,
not comparison assumptions. -/
theorem fieldPrefixEmbedding_actualCompositum
    {K F M P : Type u}
    [Field K] [Field F] [Field M] [Field P]
    [Algebra K F] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    [Algebra K P] [Algebra F P] [IsScalarTower K F P]
    (fPrefix : M →ₐ[K] P) :
    let fF : F →ₐ[K] P := IsScalarTower.toAlgHom K F P
    let Eimage : IntermediateField K P := fPrefix.fieldRange
    let Fimage : IntermediateField K P := fF.fieldRange
    let hfiniteEimage : FiniteDimensional K Eimage :=
      fPrefix.toLinearMap.finiteDimensional_range
    let : FiniteDimensional K Eimage := hfiniteEimage
    let eGeneric : (K ⊗[K] M) ≃ₐ[K] Eimage :=
      (Algebra.TensorProduct.lid K M).trans fPrefix.equivFieldRange
    let mActual := actualCompositumGenericComponentIdeal
      (A := K) (T := M) (F := K) (Omega := P)
      Eimage Fimage eGeneric
    let hmActual : mActual.IsMaximal :=
      actualCompositumGenericComponentIdeal_isMaximal
        Eimage Fimage eGeneric
    let eF : F ≃ₐ[K] Fimage := fF.equivFieldRange
    let eTensorF : (F ⊗[K] M) ≃ₐ[K] (Fimage ⊗[K] M) :=
      Algebra.TensorProduct.congr eF (AlgEquiv.refl : M ≃ₐ[K] M)
    let selected := fieldPrefixMaximalComap eTensorF.toRingEquiv mActual hmActual
    let mF := selected.val
    let : mF.IsMaximal := selected.property
    let Omega := GenericTensorFieldComponent mF
    ∃ omegaToP : Omega →ₐ[F] P,
      Function.Injective omegaToP ∧
        (∀ x : F,
          omegaToP (genericTensorFieldComponentLeft mF x) =
            algebraMap F P x) ∧
        (∀ x : M,
          omegaToP (genericTensorFieldComponentRight mF x) =
            fPrefix x) := by
  classical
  intro fF Eimage Fimage hfiniteEimage suppliedFiniteEimage eGeneric mActual hmActual eF
    eTensorF selected mF suppliedMaximalF Omega
  let product := actualCompositumGenericComponentMap Eimage Fimage eGeneric
  let C : IntermediateField K P := Eimage ⊔ Fimage
  let q : Omega →+* C :=
    Ideal.Quotient.lift mF (product.toRingHom.comp eTensorF.toRingEquiv.toRingHom)
      fun _ hx ↦ hx
  have eval (x : F) (y : M) :
      (q (Ideal.Quotient.mk mF (x ⊗ₜ[K] y)) : P) = (product (eF x ⊗ₜ[K] y) : P) := rfl
  let omegaToP : Omega →ₐ[F] P :=
    { C.val.toRingHom.comp q with
      commutes' := fun x ↦ (eval x 1).trans
        (actualCompositumGenericComponentMap_tmul_left_coe Eimage Fimage eGeneric (eF x)) }
  refine ⟨omegaToP, omegaToP.injective, omegaToP.commutes, fun x ↦ (eval 1 x).trans ?_⟩
  rw [map_one]
  refine (actualCompositumGenericComponentMap_tmul_right_coe Eimage Fimage eGeneric x).trans ?_
  simpa only [eGeneric, AlgEquiv.trans_apply, Algebra.TensorProduct.lid_tmul, one_smul]
    using AlgHom.equivFieldRange_apply_coe (f := fPrefix) x

end EtaleFundamentalGroups.Kummer

end
