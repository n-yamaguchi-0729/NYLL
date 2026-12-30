/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkHenselianEquivariance
public import Nyll.EtaleFundamentalGroups.StrictHenselian.NormalizationPrimeStalkFraction
public import Nyll.EtaleFundamentalGroups.StrictHenselian.NormalizationPrimeOrdinaryHenselization

/-! # Decomposition action on the original geometric stalk and fraction embedding -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing EtaleFundamentalGroups.Inertia
open scoped Pointwise

namespace EtaleFundamentalGroups.StrictHenselian

universe u v

attribute [local instance] normalizationInertiaImageAction

variable (A : Type u) (K : Type v) (L : Type u)
  [CommRing A] [IsDomain A] [IsLocalRing A] [IsIntegrallyClosed A]
  [Field K] [Field L] [Algebra A K] [IsFractionRing A K]
  [Algebra A L] [Algebra K L] [IsScalarTower A K L] [IsGalois K L] [IsSepClosed L]

/-- The original decomposition automorphism acts on the actual strict local
stalk and its true generic embedding into the original ambient field. -/
theorem exists_normalizationPrimeStalkEquiv_intertwines_decomposition
    (Q : Ideal (integralClosure A L)) [Q.IsMaximal]
    (σ : MulAction.stabilizer Gal(L/K) Q) :
    let _ : Algebra.IsAlgebraic A L :=
      (IsFractionRing.comap_isAlgebraic_iff (A := A) (K := K) (C := L)).mpr inferInstance
    let _ : FaithfulSMul A L :=
      (Module.isTorsionFree_iff_faithfulSMul (R := A) (A := L)).mp
        (Module.IsTorsionFree.trans_faithfulSMul A K L)
    let S := Localization.AtPrime Q
    let _ : HenselianLocalRing S :=
      (integralClosure_primeLocalization_strictHenselian_of_algebraic A L Q).1
    let _ : IsSepClosed (ResidueField S) :=
      (integralClosure_primeLocalization_strictHenselian_of_algebraic A L Q).2
    let f := integralClosurePrimeBaseMap A L Q
    let τ := SchemeTheory.stabilizerLocalizationRingEquiv (integralClosure A L) Gal(L/K) Q σ
    let δ := ResidueField.mapEquiv τ
    let φ := (residue S).comp f
    let D := geometricStalk (Spec.map (CommRingCat.ofHom φ))
    let i := geometricStalkFractionToNormalizationField A L Q
    ∃ E : D ≃+* D,
      (∀ a : A, E (geometricStalkStructureMap φ a) = geometricStalkStructureMap φ a) ∧
      (∀ x : D, geometricStalkEvaluation (Spec.map (CommRingCat.ofHom φ)) (E x) =
        δ (geometricStalkEvaluation (Spec.map (CommRingCat.ofHom φ)) x)) ∧
      ∀ x : D, i (algebraMap D (FractionRing D) (E x)) =
        σ.val (i (algebraMap D (FractionRing D) x)) := by
  intro alg faith S hS hResid f τ δ φ D i
  let j := integralClosurePrimeToAmbientField A K L Q
  have hj : σ.val.toRingHom.comp j = j.comp τ.toRingHom :=
    integralClosurePrimeToAmbientField_comp_decomposition A K L Q σ
  have hbase : τ.toRingHom.comp f = f := by
    apply RingHom.ext
    intro a
    apply integralClosurePrimeToAmbientField_injective A K L Q
    have ha := RingHom.congr_fun (integralClosurePrimeToAmbientField_comp_baseMap A K L Q) a
    change j (τ (f a)) = j (f a)
    have hfixed : σ.val (algebraMap A L a) = algebraMap A L a := by
      rw [IsScalarTower.algebraMap_apply A K L]
      exact σ.val.commutes _
    exact (RingHom.congr_fun hj (f a)).symm.trans
      ((congrArg σ.val ha).trans (hfixed.trans ha.symm))
  have : IsLocalHom τ.toRingHom :=
    isLocalHom_of_leftInverse τ.symm.toRingHom τ.symm_apply_apply
  have hres : (residue S).comp τ.toRingHom = δ.toRingHom.comp (residue S) := by
    apply RingHom.ext
    intro s
    exact (ResidueField.map_residue τ.toRingHom s).symm
  obtain ⟨E, he₀, he₁, he₂⟩ :=
    exists_geometricStalkEquiv_intertwiningHenselian f τ δ hbase hres
  refine ⟨E, he₀, he₁, ?_⟩
  intro x
  let g := geometricStalkToHenselian f
  have hi : i.comp (algebraMap D (FractionRing D)) = j.comp g :=
    geometricStalkFractionToNormalizationField_comp_stalk A K L Q
  calc
    _ = j (g (E x)) := RingHom.congr_fun hi (E x)
    _ = j (τ (g x)) := congrArg j (RingHom.congr_fun he₂ x).symm
    _ = σ.val (j (g x)) := (RingHom.congr_fun hj (g x)).symm
    _ = _ := congrArg σ.val (RingHom.congr_fun hi x).symm

end EtaleFundamentalGroups.StrictHenselian
