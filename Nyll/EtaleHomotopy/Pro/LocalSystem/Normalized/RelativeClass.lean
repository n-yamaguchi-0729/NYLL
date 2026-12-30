/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.RelativeSequence
public import Mathlib.Algebra.Homology.ConcreteCategory

/-!
# Relative cocycles and the connecting map on representatives

For any cochain extending a cocycle on the subcomplex, its differential
represents the connecting image in relative cohomology.
-/

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex

universe u

namespace EtaleHomotopy.LocalSystem

variable {A X : SSet.{u}} (L : LocalSystem X Ab.{u}) (i : A ⟶ X) {n : ℕ}

local instance : HasForget₂ Ab.{u} Ab.{u} := ⟨𝟭 _, rfl⟩

local instance : (forget₂ Ab.{u} Ab.{u}).Additive :=
  inferInstanceAs (𝟭 Ab.{u}).Additive

local instance : (forget₂ Ab.{u} Ab.{u}).PreservesHomology :=
  inferInstanceAs (𝟭 Ab.{u}).PreservesHomology

/-- Class of a relative cocycle. -/
def relativeClass (v : (L.relativeCochains i).X n)
    (hv : (L.relativeCochains i).d n (n + 1) v = 0) : L.relativeCohomology i n :=
  (L.relativeCochains i).homologyπ n
    ((L.relativeCochains i).cyclesMk v (n + 1) (CochainComplex.next ℕ n) hv)

theorem relativeClass_homologyι (v : (L.relativeCochains i).X n)
    (hv : (L.relativeCochains i).d n (n + 1) v = 0) :
    (L.relativeCochains i).homologyι n (L.relativeClass i v hv) =
      (L.relativeCochains i).pOpcycles n v := by
  let C := L.relativeCochains i
  let x := C.cyclesMk v (n + 1) (CochainComplex.next ℕ n) hv
  exact (ConcreteCategory.congr_hom (C.homology_π_ι n) x).trans
    (congrArg (C.pOpcycles n) (C.i_cyclesMk v _ (CochainComplex.next ℕ n) hv))

/-- A map of relative cochain complexes acts on classes by its degreewise map. -/
theorem relativeClass_map {B Y : SSet.{u}} {M : LocalSystem Y Ab.{u}} {j : B ⟶ Y}
    (F : L.relativeCochains i ⟶ M.relativeCochains j)
    (v : (L.relativeCochains i).X n) (hv : (L.relativeCochains i).d n (n + 1) v = 0)
    (w : (M.relativeCochains j).X n) (hw : (M.relativeCochains j).d n (n + 1) w = 0)
    (e : F.f n v = w) :
    homologyMap F n (L.relativeClass i v hv) = M.relativeClass j w hw := by
  let D := M.relativeCochains j
  apply (AddCommGrpCat.mono_iff_injective (D.homologyι n)).mp inferInstance
  exact (ConcreteCategory.congr_hom (homologyι_naturality F n) (L.relativeClass i v hv)).trans
    ((congrArg (opcyclesMap F n) (L.relativeClass_homologyι i v hv)).trans
      ((ConcreteCategory.congr_hom (p_opcyclesMap F n) v).trans
        ((congrArg (D.pOpcycles n) e).trans (M.relativeClass_homologyι j w hw).symm)))

/-- A zero relative class is precisely a relative coboundary. -/
theorem relativeClass_eq_zero_iff (v : (L.relativeCochains i).X n)
    (hv : (L.relativeCochains i).d n (n + 1) v = 0) :
    L.relativeClass i v hv = 0 ↔
      ∃ w : (L.relativeCochains i).X (n - 1), (L.relativeCochains i).d (n - 1) n w = v := by
  let C := L.relativeCochains i
  let x := C.cyclesMk v (n + 1) (CochainComplex.next ℕ n) hv
  have hx : C.iCycles n x = v := C.i_cyclesMk v _ (CochainComplex.next ℕ n) hv
  let S := ShortComplex.mk _ _ (C.toCycles_comp_homologyπ (n - 1) n)
  have hp : (ComplexShape.up ℕ).prev n = n - 1 := by
    cases n with
    | zero => exact CochainComplex.prev_nat_zero
    | succ i => exact CochainComplex.prev_nat_succ i
  have he := S.exact_of_g_is_cokernel (C.homologyIsCokernel (n - 1) n hp)
  refine (S.ab_exact_iff_function_exact.mp he x).trans (exists_congr fun w ↦ ?_)
  have hi := (AddCommGrpCat.mono_iff_injective (C.iCycles n)).mp inferInstance
  exact hi.eq_iff.symm.trans (Iff.of_eq
    (congrArg₂ Eq (ConcreteCategory.congr_hom (C.toCycles_i (n - 1) n) w) hx))

/-- Compute the connecting map by taking the differential of any extension. -/
theorem relativeδ_normalizedClass [Mono i] (z : (L.pullback i).normalizedCocycles n)
    (v : L.normalizedCochains.X n) (hv : (L.restrictNormalized i).f n v = z.val)
    (w : (L.relativeCochains i).X (n + 1)) (hw : w.val = L.normalizedCochains.d n (n + 1) v) :
    L.relativeδ i n ((L.pullback i).normalizedClass n z) =
      L.relativeClass i w (Subtype.ext ((congrArg
        (L.normalizedCochains.d (n + 1) (n + 2)) hw).trans
          (ConcreteCategory.congr_hom (L.normalizedCochains.d_comp_d n (n + 1) (n + 2)) v))) := by
  let M := L.pullback i
  let C := M.normalizedCochains
  let x := C.cyclesMk z.val (n + 1) (CochainComplex.next ℕ n) z.property
  have hx : (M.normalizedCyclesEquiv n).symm z = x := by
    apply (AddCommGrpCat.mono_iff_injective (C.iCycles n)).mp inferInstance
    exact (M.iCycles_normalizedCyclesEquiv_symm z).trans
      (C.i_cyclesMk z.val _ (CochainComplex.next ℕ n) z.property).symm
  have h : (M.normalizedCohomologyIso n).inv (M.normalizedClass n z) = C.homologyπ n x := by
    exact (ConcreteCategory.congr_hom (M.normalizedCohomologyIso n).hom_inv_id
      (C.homologyπ n ((M.normalizedCyclesEquiv n).symm z))).trans (congrArg (C.homologyπ n) hx)
  exact (congrArg ((L.relativeSequence_shortExact i).δ n (n + 1) rfl) h).trans
    ((L.relativeSequence_shortExact i).δ_apply n (n + 1) rfl z.val z.property v hv w hw
      (n + 2) (CochainComplex.next ℕ (n + 1)))

end EtaleHomotopy.LocalSystem
