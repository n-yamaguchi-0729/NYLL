/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.ClassMap

/-!
# Primitives of a normalized cocycle modulo coboundaries

A solution to `δu = z` is represented by a normalized cochain. The object
of opcycles quotients out exactly the ambiguity of a coboundary. Each
nonempty fiber of the induced differential is consequently a torsor for
the local cohomology group in the degree of the primitive.
-/

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex

universe u

namespace EtaleHomotopy.LocalSystem

variable {X : SSet.{u}} (L : LocalSystem X Ab.{u}) {n : ℕ}
  (z : L.normalizedCocycles (n + 1))

/-- Solutions of the specified equation, modulo normalized coboundaries. -/
abbrev normalizedSolution :=
  {x : L.normalizedCochains.opcycles n // L.normalizedCochains.fromOpcycles n (n + 1) x = z.val}

/-- The class of a particular primitive. -/
def normalizedSolutionOf (v : L.normalizedCochains.X n)
    (h : L.normalizedCochains.d n (n + 1) v = z.val) : L.normalizedSolution z :=
  ⟨L.normalizedCochains.pOpcycles n v,
    (ConcreteCategory.congr_hom (L.normalizedCochains.p_fromOpcycles n (n + 1)) v).trans h⟩

theorem exists_normalizedSolutionOf (x : L.normalizedSolution z) :
    ∃ (v : L.normalizedCochains.X n) (h : L.normalizedCochains.d n (n + 1) v = z.val),
      L.normalizedSolutionOf z v h = x := by
  let C := L.normalizedCochains
  obtain ⟨v, hv⟩ := (AddCommGrpCat.epi_iff_surjective (C.pOpcycles n)).mp inferInstance x.val
  exact ⟨v, (ConcreteCategory.congr_hom (C.p_fromOpcycles n (n + 1)) v).symm.trans
    ((congrArg (C.fromOpcycles n (n + 1)) hv).trans x.property), Subtype.ext hv⟩

/-- Equality of solutions means that the two primitives differ by a coboundary. -/
theorem normalizedSolutionOf_eq_iff (v w : L.normalizedCochains.X n)
    (hv : L.normalizedCochains.d n (n + 1) v = z.val)
    (hw : L.normalizedCochains.d n (n + 1) w = z.val) :
    L.normalizedSolutionOf z v hv = L.normalizedSolutionOf z w hw ↔
      ∃ u : L.normalizedCochains.X (n - 1), L.normalizedCochains.d (n - 1) n u = v - w := by
  let C := L.normalizedCochains
  let S := ShortComplex.mk _ _ (C.d_pOpcycles (n - 1) n)
  have hp : (ComplexShape.up ℕ).prev n = n - 1 := by
    cases n with
    | zero => exact CochainComplex.prev_nat_zero
    | succ i => exact CochainComplex.prev_nat_succ i
  have h := S.exact_of_g_is_cokernel (C.opcyclesIsCokernel (n - 1) n hp)
  rw [Subtype.ext_iff]
  change C.pOpcycles n v = C.pOpcycles n w ↔ _
  rw [← sub_eq_zero, ← map_sub]
  exact (S.ab_exact_iff_function_exact.mp h) (v - w)

/-- The obstruction to solving the equation is the local cohomology class of `z`. -/
theorem normalizedSolution_nonempty_iff :
    Nonempty (L.normalizedSolution z) ↔ L.normalizedClass (n + 1) z = 0 := by
  rw [L.normalizedClass_eq_zero_iff]
  constructor
  · rintro ⟨x⟩
    obtain ⟨v, hv, _⟩ := L.exists_normalizedSolutionOf z x
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨L.normalizedSolutionOf z v hv⟩

/-- The class of a cocycle considered as a cochain modulo coboundaries. -/
def solutionInclusion (n : ℕ) : L.cohomology n ⟶ L.normalizedCochains.opcycles n :=
  (L.normalizedCohomologyIso n).inv ≫ L.normalizedCochains.homologyι n

/-- Translate a solution by a local cohomology class. -/
def solutionShift (a : L.cohomology n) (x : L.normalizedSolution z) : L.normalizedSolution z :=
  ⟨L.solutionInclusion n a + x.val, by
    have h := ConcreteCategory.congr_hom
      (L.normalizedCochains.homologyι_comp_fromOpcycles n (n + 1))
      ((L.normalizedCohomologyIso n).inv a)
    exact (map_add (L.normalizedCochains.fromOpcycles n (n + 1)).hom _ _).trans
      ((congrArg₂ (· + ·) h x.property).trans (zero_add _))⟩

theorem solutionShift_zero (x : L.normalizedSolution z) : L.solutionShift z 0 x = x :=
  Subtype.ext ((congrArg (· + x.val) (map_zero (L.solutionInclusion n).hom)).trans (zero_add _))

theorem solutionShift_add (a b : L.cohomology n) (x : L.normalizedSolution z) :
    L.solutionShift z (a + b) x = L.solutionShift z a (L.solutionShift z b x) :=
  Subtype.ext ((congrArg (· + x.val) (map_add (L.solutionInclusion n).hom a b)).trans
    (add_assoc _ _ _))

/-- Once a solution is chosen, every other solution differs by a unique class. -/
theorem solutionShift_bijective (x : L.normalizedSolution z) :
    Function.Bijective (fun a ↦ L.solutionShift z a x) := by
  let C := L.normalizedCochains
  let e := L.normalizedCohomologyIso n
  constructor
  · intro a b h
    have hi : Mono (L.solutionInclusion n) := inferInstanceAs (Mono (e.inv ≫ C.homologyι n))
    apply (AddCommGrpCat.mono_iff_injective (L.solutionInclusion n)).mp hi
    exact add_right_cancel (congrArg Subtype.val h)
  · intro y
    let S := ShortComplex.mk _ _ (C.homologyι_comp_fromOpcycles n (n + 1))
    have h := S.exact_of_f_is_kernel (C.homologyIsKernel n (n + 1) (CochainComplex.next ℕ n))
    have t : C.fromOpcycles n (n + 1) (y.val - x.val) = 0 :=
      (map_sub (C.fromOpcycles n (n + 1)).hom _ _).trans (sub_eq_zero.mpr
        (y.property.trans x.property.symm))
    obtain ⟨u, hu⟩ := S.ab_exact_iff.mp h _ t
    have k := ConcreteCategory.congr_hom e.hom_inv_id u
    exact ⟨e.hom u, Subtype.ext ((congrArg (· + x.val)
      ((congrArg (C.homologyι n) k).trans hu)).trans (sub_add_cancel _ _))⟩

end EtaleHomotopy.LocalSystem
