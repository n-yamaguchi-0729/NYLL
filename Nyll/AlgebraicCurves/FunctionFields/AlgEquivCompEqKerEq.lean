/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing

/-! # Recovering a field embedding from the kernel of a presentation -/

public section

namespace AlgebraicCurve

/-- First descend the second map to the actual range of the first. The common
kernel gives injectivity there, so the map extends to the generated field. -/
theorem exists_algHom_comp_eq_of_ker_eq_of_closure_range_eq_top
    {K R F F' : Type*} [Field K] [CommRing R] [Field F] [Field F']
    [Algebra K R] [Algebra K F] [Algebra K F']
    (α : R →ₐ[K] F) (β : R →ₐ[K] F')
    (hker : RingHom.ker α.toRingHom = RingHom.ker β.toRingHom)
    (hgen : Subfield.closure (Set.range α) = ⊤) :
    ∃ φ : F →ₐ[K] F', φ.comp α = β := by
  have same : RingHom.ker α.rangeRestrict.toRingHom = RingHom.ker β.toRingHom := by
    rw [← hker]
    apply Ideal.ext
    intro r
    exact ⟨fun h => congrArg Subtype.val (show α.rangeRestrict r = 0 from h),
      fun h => Subtype.ext (show α r = 0 from h)⟩
  let g := α.rangeRestrict.liftOfSurjective α.rangeRestrict_surjective β same.le
  have hg (r : R) : g (α.rangeRestrict r) = β r :=
    AlgHom.liftOfSurjective_apply α.rangeRestrict α.rangeRestrict_surjective β same.le r
  have inj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro x hx
    obtain ⟨r, rfl⟩ := α.rangeRestrict_surjective x
    rw [hg] at hx
    exact RingHom.mem_ker.mp (same.ge (RingHom.mem_ker.mpr hx))
  have : FaithfulSMul α.range F :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
  have : IsFractionRing α.range F := by
    refine IsFractionRing.of_field α.range F fun z => ?_
    have hz : z ∈ Subfield.closure (Set.range α) := hgen.symm ▸ Subfield.mem_top z
    have le : Subring.closure (Set.range α) ≤ α.range.toSubring :=
      Subring.closure_le.mpr (fun _ h => h)
    obtain ⟨r, hr, s, hs, eq⟩ := Subfield.mem_closure_iff.mp hz
    exact ⟨⟨r, le hr⟩, ⟨s, le hs⟩, eq.symm⟩
  refine ⟨IsFractionRing.liftAlgHom inj, AlgHom.ext fun r => ?_⟩
  change IsFractionRing.liftAlgHom inj (algebraMap α.range F (α.rangeRestrict r)) = β r
  rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  exact hg r

theorem exists_algEquiv_comp_eq_of_ker_eq_of_closure_range_eq_top_of_finrankAlong_eq
    {K E R F F' : Type*} [Field K] [Field E] [CommRing R] [Field F] [Field F']
    [Algebra K E] [Algebra K R] [Algebra K F] [Algebra K F']
    (j : E →ₐ[K] R) (α : R →ₐ[K] F) (β : R →ₐ[K] F')
    (hker : RingHom.ker α.toRingHom = RingHom.ker β.toRingHom)
    (hgen : Subfield.closure (Set.range α) = ⊤)
    (hfin : FiniteAlong K (α.comp j)) (hfin' : FiniteAlong K (β.comp j))
    (hdeg : finrankAlong K (α.comp j) = finrankAlong K (β.comp j)) :
    ∃ ι : F ≃ₐ[K] F', (ι : F →ₐ[K] F').comp α = β := by
  obtain ⟨φ, eq⟩ := exists_algHom_comp_eq_of_ker_eq_of_closure_range_eq_top α β hker hgen
  let : Algebra E F := algebraAlong (α.comp j)
  let : Algebra E F' := algebraAlong (β.comp j)
  have : Module.Finite E F := hfin
  have : Module.Finite E F' := hfin'
  let ψ : F →ₐ[E] F' :=
    { toRingHom := φ.toRingHom, commutes' := fun e => DFunLike.congr_fun eq (j e) }
  have rank : Module.finrank E F = Module.finrank E F' := hdeg
  have surj : Function.Surjective ψ.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mp ψ.injective
  exact ⟨AlgEquiv.ofBijective φ ⟨φ.injective, surj⟩, eq⟩

end AlgebraicCurve
