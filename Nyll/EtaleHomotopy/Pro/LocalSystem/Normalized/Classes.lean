/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.Naturality
public import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Normalized representatives of local cohomology classes

The class of a normalized cocycle lies in the cohomology of the original
complex. Every class admits such a representative and two representatives
agree exactly when their difference is a normalized coboundary.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u

namespace EtaleHomotopy.LocalSystem

variable {X Y : SSet.{u}} (L : LocalSystem X Ab.{u}) {n : ℕ}

/-- Normalized cocycles, expressed by the equation on the differential. -/
def normalizedCocycles (n : ℕ) : AddSubgroup (L.normalizedCochains.X n) :=
  (L.normalizedCochains.d n (n + 1)).hom.ker

/-- The abstract cycles of the normalized complex are its explicit cocycles. -/
def normalizedCyclesEquiv (n : ℕ) :
    L.normalizedCochains.cycles n ≃+ L.normalizedCocycles n := by
  let C := L.normalizedCochains
  let a := (C.iCycles n).hom.codRestrict (L.normalizedCocycles n)
    (fun x ↦ ConcreteCategory.congr_hom (C.iCycles_d n (n + 1)) x)
  refine AddEquiv.ofBijective a ⟨fun x y h ↦ ?_, fun z ↦ ?_⟩
  · exact (AddCommGrpCat.mono_iff_injective (C.iCycles n)).mp inferInstance
      (congrArg Subtype.val h)
  · let S := ShortComplex.mk _ _ (C.iCycles_d n (n + 1))
    have h := S.exact_of_f_is_kernel (C.cyclesIsKernel n (n + 1) (CochainComplex.next ℕ n))
    obtain ⟨x, hx⟩ := (S.ab_exact_iff.mp h) z.val z.property
    exact ⟨x, Subtype.ext hx⟩

theorem iCycles_normalizedCyclesEquiv_symm (z : L.normalizedCocycles n) :
    L.normalizedCochains.iCycles n ((L.normalizedCyclesEquiv n).symm z) = z.val :=
  congrArg Subtype.val ((L.normalizedCyclesEquiv n).apply_symm_apply z)

/-- The class of a normalized cocycle in simplicial cohomology with local coefficients. -/
def normalizedClass (n : ℕ) : L.normalizedCocycles n →+ L.cohomology n :=
  (L.normalizedCochains.homologyπ n ≫ (L.normalizedCohomologyIso n).hom).hom.comp
    (L.normalizedCyclesEquiv n).symm.toAddMonoidHom

theorem normalizedClass_surjective (n : ℕ) : Function.Surjective (L.normalizedClass n) :=
  ((AddCommGrpCat.epi_iff_surjective
    (L.normalizedCochains.homologyπ n ≫ (L.normalizedCohomologyIso n).hom)).mp
      inferInstance).comp (L.normalizedCyclesEquiv n).symm.surjective

/-- The class of a cocycle vanishes precisely when it has a normalized primitive.
In degree zero the incoming map is zero. -/
theorem normalizedClass_eq_zero_iff (z : L.normalizedCocycles n) :
    L.normalizedClass n z = 0 ↔
      ∃ w : L.normalizedCochains.X (n - 1), L.normalizedCochains.d (n - 1) n w = z.val := by
  let C := L.normalizedCochains
  let a := (L.normalizedCyclesEquiv n).symm z
  have ha : C.iCycles n a = z.val := L.iCycles_normalizedCyclesEquiv_symm z
  have hp : (ComplexShape.up ℕ).prev n = n - 1 := by
    cases n with
    | zero => exact CochainComplex.prev_nat_zero
    | succ i => exact CochainComplex.prev_nat_succ i
  constructor
  · intro h
    have t : C.homologyπ n a = 0 := by
      apply (AddCommGrpCat.mono_iff_injective (L.normalizedCohomologyIso n).hom).mp inferInstance
      exact h.trans (map_zero (L.normalizedCohomologyIso n).hom.hom).symm
    let S := ShortComplex.mk _ _ (C.toCycles_comp_homologyπ (n - 1) n)
    have e := S.exact_of_g_is_cokernel (C.homologyIsCokernel (n - 1) n hp)
    obtain ⟨w, hw⟩ := S.ab_exact_iff.mp e a t
    exact ⟨w, (ConcreteCategory.congr_hom (C.toCycles_i (n - 1) n) w).symm.trans
      ((congrArg (C.iCycles n) hw).trans ha)⟩
  · rintro ⟨w, hw⟩
    have t : a = C.toCycles (n - 1) n w := by
      apply (AddCommGrpCat.mono_iff_injective (C.iCycles n)).mp inferInstance
      exact ha.trans (hw.symm.trans
        (ConcreteCategory.congr_hom (C.toCycles_i (n - 1) n) w).symm)
    change (L.normalizedCohomologyIso n).hom (C.homologyπ n a) = 0
    rw [t]
    exact (congrArg (L.normalizedCohomologyIso n).hom
      (ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ (n - 1) n) w)).trans
        (map_zero (L.normalizedCohomologyIso n).hom.hom)

/-- Equality of classes is witnessed by a normalized coboundary. -/
theorem normalizedClass_eq_iff (z w : L.normalizedCocycles n) :
    L.normalizedClass n z = L.normalizedClass n w ↔
      ∃ u : L.normalizedCochains.X (n - 1),
        L.normalizedCochains.d (n - 1) n u = z.val - w.val := by
  rw [← sub_eq_zero, ← map_sub]
  exact L.normalizedClass_eq_zero_iff (z - w)

end EtaleHomotopy.LocalSystem
