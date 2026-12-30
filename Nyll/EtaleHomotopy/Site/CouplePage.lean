/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.ExactCouple

/-!
# The page of an exact couple

The page is a homological complex of abelian groups in Mathlib's
cohomological spectral sequence convention. We record the two basic
representative criteria for its cycles and homology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy

namespace ExactCouple

open HomologicalComplex

noncomputable section

variable {r : ℤ} (C : ExactCouple.{u} r) {x y : Grade}

/-- The page of the exact couple. -/
abbrev page : HomologicalComplex Ab.{u} (ComplexShape.up' (r, 1 - r)) where
  X := C.E
  d x y := if h : next r x = y then AddCommGrpCat.ofHom (C.δ h) else 0
  shape _ _ h := dite_eq_right h
  d_comp_d' x y z h g := by
    rw [dite_eq_left (show next r x = y from h), dite_eq_left (show next r y = z from g)]
    apply ConcreteCategory.hom_ext
    exact fun a ↦ C.δ_δ h g a

/-- The internal differential on the page at two successive bidegrees. -/
theorem page_d (h : next r x = y) : C.page.d x y = AddCommGrpCat.ofHom (C.δ h) :=
  dite_eq_left h

/-- Cycle criterion on the page. -/
theorem cycle_iff (h : next r x = y) (a : C.E x) :
    C.δ h a = 0 ↔ ∃ z : C.page.cycles x, C.page.iCycles x z = a := by
  let S := ShortComplex.mk _ _ (C.page.iCycles_d x y)
  have hs : S.Exact := S.exact_of_f_is_kernel
    (C.page.cyclesIsKernel _ _ (ComplexShape.next_eq' _ h))
  constructor
  · intro ha
    refine (ShortComplex.ab_exact_iff S).mp hs a ?_
    change C.page.d x y a = 0
    rw [C.page_d h]
    exact ha
  · rintro ⟨z, rfl⟩
    have he := ConcreteCategory.congr_hom (C.page.iCycles_d x y) z
    rw [C.page_d h] at he
    exact he

/-- Projection of cycles to homology vanishes exactly on boundaries. -/
theorem boundary_iff (h : next r x = y) (z : C.page.cycles y) :
    C.page.homologyπ y z = 0 ↔ ∃ a : C.E x, C.δ h a = C.page.iCycles y z := by
  let S := ShortComplex.mk _ _ (C.page.toCycles_comp_homologyπ x y)
  have hs : S.Exact := S.exact_of_g_is_cokernel
    (C.page.homologyIsCokernel _ _ (ComplexShape.prev_eq' _ h))
  have ht (a : C.E x) :
      C.page.iCycles y (C.page.toCycles x y a) = C.δ h a := by
    rw [← ConcreteCategory.comp_apply, toCycles_i, C.page_d h]
    rfl
  constructor
  · intro hz
    obtain ⟨a, ha⟩ := (ShortComplex.ab_exact_iff S).mp hs z hz
    exact ⟨a, (ht a).symm.trans (congrArg _ ha)⟩
  · rintro ⟨a, ha⟩
    have h' : C.page.toCycles x y a = z :=
      (AddCommGrpCat.mono_iff_injective (C.page.iCycles y)).mp inferInstance
        ((ht a).trans ha)
    rw [← h', ← ConcreteCategory.comp_apply, toCycles_comp_homologyπ]
    rfl

end

end ExactCouple

end EtaleHomotopy
