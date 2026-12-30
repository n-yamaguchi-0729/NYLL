/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Submodule
public import StacksFrontier.RingTheory.Flat.LocalCriterionVariant.Criterion

/-!
# Local flatness criterion at a prime
-/

@[expose] public section

open IsLocalRing

/-- For a module finite over a Noetherian local `R`-algebra, flatness over `R` follows from
injectivity of the tensor map from the inverse image of the maximal ideal. -/
theorem Module.flat_of_comap_maximalIdeal_rTensor_injective
    {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [IsNoetherianRing R] [IsNoetherianRing S] [IsLocalRing S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] [Module.Finite S M]
    (p : Ideal R) (hp : (IsLocalRing.maximalIdeal S).comap (algebraMap R S) = p)
    (h : Function.Injective (p.subtype.rTensor M)) :
    Module.Flat R M := by
  let : p.IsPrime := hp ▸
    (inferInstance : ((maximalIdeal S).comap (algebraMap R S)).IsPrime)
  let q := maximalIdeal S
  let T := Localization.AtPrime p
  have hlocalT : IsLocalRing T := IsLocalization.AtPrime.isLocalRing T p
  let j := @maximalIdeal T _ hlocalT
  let : IsLocalization q.primeCompl S :=
    IsLocalization.of_le_isUnit_of_bijective (by
      rintro _ ⟨s, hs, rfl⟩
      change IsUnit (algebraMap S S s)
      rw [Algebra.algebraMap_self, RingHom.id_apply]
      exact notMem_maximalIdeal.mp hs)
      Function.bijective_id
  let e := IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) S
  let φ : T →+* S := e.toRingHom.comp (Localization.localRingHom p q (algebraMap R S) hp.symm)
  have hφ (r : R) : φ (algebraMap R T r) = algebraMap R S r := by
    change e (Localization.localRingHom p q (algebraMap R S) hp.symm
      (algebraMap R T r)) = _
    rw [Localization.localRingHom_to_map, e.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  let : Algebra (Localization.AtPrime p) S := φ.toAlgebra
  have hmap := RingHom.algebraMap_toAlgebra φ
  have := @IsScalarTower.of_algebraMap_eq R T S _ _ _ _ φ.toAlgebra _
    fun r ↦ (hφ r).symm
  have hlocal : IsLocalHom φ := by
    let f := Localization.localRingHom p q (algebraMap R S) hp.symm
    have hf : IsLocalHom f := Localization.isLocalHom_localRingHom p q (algebraMap R S) hp.symm
    have he : IsLocalHom e.toRingHom := ⟨fun y hy ↦ by
      have hy' := e.symm.toRingHom.isUnit_map hy
      change IsUnit (e.symm (e y)) at hy'
      simpa only [e.symm_apply_apply] using hy'⟩
    exact @RingHom.isLocalHom_comp T (Localization.AtPrime q) S _ _ _ e.toRingHom f he hf
  have hlocalMap : IsLocalHom (@algebraMap T S _ _ φ.toAlgebra) := by
    rw [hmap]
    exact hlocal
  let : Module (Localization.AtPrime p) M := Module.compHom M φ
  have hTSM := @IsScalarTower.of_compHom T S M _ _ φ.toAlgebra _
  have hRTM := @IsScalarTower.of_algebraMap_smul R T M _ _ _
    (Module.compHom M φ).toDistribMulAction.toMulAction _ fun r x ↦ by
      change φ (algebraMap R T r) • x = r • x
      rw [hφ, IsScalarTower.algebraMap_smul]
  have hT : Function.Injective (j.subtype.rTensor M) := by
    have hj : p.map (algebraMap R T) = j := Localization.AtPrime.map_eq_maximalIdeal (I := p)
    rw [← hj]
    exact @Ideal.rTensor_subtype_map_injective R _ T _ _ p M _ _
      (Module.compHom M φ) hRTM h
  let : IsNoetherianRing T := IsLocalization.isNoetherianRing p.primeCompl T inferInstance
  have hjmax : j.IsMaximal := @maximalIdeal.isMaximal T _ hlocalT
  apply (@Module.flat_iff_of_isLocalization R T _ _ _ p.primeCompl _ M _ _
    (Module.compHom M φ) hRTM).mp
  refine @Module.Flat.of_rTensor_subtype_injective_of_flat_quotient T S M _ _ hlocalT _ _ _
    φ.toAlgebra hlocalMap _ (Module.compHom M φ) _ hTSM _ j hjmax.ne_top hT ?_
  let field := @Ideal.Quotient.field T _ j hjmax
  exact @Module.Flat.of_free _ _ _ _ _
    (@Module.Free.of_divisionRing _ _ field.toDivisionRing _ _)
