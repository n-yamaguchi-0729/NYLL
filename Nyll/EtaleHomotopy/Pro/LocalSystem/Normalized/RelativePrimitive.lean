/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.RelativeClass
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.RelativeExtension

/-!
# A normalized primitive with prescribed restriction

Given a cocycle on the ambient space and a primitive on a subcomplex, the
differential of an extension of the primitive minus the cocycle defines
a relative class. It vanishes precisely when the primitive extends.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy.LocalSystem

variable {A X : SSet.{u}} (L : LocalSystem X Ab.{u}) (i : A ⟶ X) [Mono i] {n : ℕ}
  (z : L.normalizedCocycles (n + 1)) (v : (L.pullback i).normalizedCochains.X n)
  (hv : (L.pullback i).normalizedCochains.d n (n + 1) v =
    (L.restrictNormalized i).f (n + 1) z.val)

/-- The defect of the extension by zero is a relative cochain. -/
def relativeDefect : (L.relativeCochains i).X (n + 1) :=
  ⟨L.normalizedCochains.d n (n + 1) (L.extendNormalizedByZero i v) - z.val, by
    change (L.restrictNormalized i).f (n + 1) (_ - z.val) = 0
    rw [map_sub, sub_eq_zero]
    exact (ConcreteCategory.congr_hom ((L.restrictNormalized i).comm n (n + 1))
      (L.extendNormalizedByZero i v)).symm.trans
        ((congrArg ((L.pullback i).normalizedCochains.d n (n + 1))
          (L.restrictNormalized_extendByZero i v)).trans hv)⟩

theorem d_relativeDefect :
    (L.relativeCochains i).d (n + 1) (n + 2) (L.relativeDefect i z v hv) = 0 := by
  apply Subtype.ext
  change L.normalizedCochains.d (n + 1) (n + 2)
    (L.normalizedCochains.d n (n + 1) (L.extendNormalizedByZero i v) - z.val) = 0
  rw [map_sub, sub_eq_zero]
  exact (ConcreteCategory.congr_hom (L.normalizedCochains.d_comp_d n (n + 1) (n + 2))
    (L.extendNormalizedByZero i v)).trans (Eq.symm z.property)

/-- The obstruction class of the prescribed primitive on the subcomplex. -/
def relativePrimitiveObstruction : L.relativeCohomology i (n + 1) :=
  L.relativeClass i (L.relativeDefect i z v hv) (L.d_relativeDefect i z v hv)

/-- The obstruction vanishes exactly for primitives admitting an extension. -/
theorem relativePrimitiveObstruction_eq_zero_iff :
    L.relativePrimitiveObstruction i z v hv = 0 ↔
      ∃ u : L.normalizedCochains.X n, L.normalizedCochains.d n (n + 1) u = z.val ∧
        (L.restrictNormalized i).f n u = v := by
  let C := L.normalizedCochains
  let e := L.extendNormalizedByZero i v
  refine (L.relativeClass_eq_zero_iff i _ _).trans ?_
  constructor
  · rintro ⟨w, hw⟩
    change (L.relativeCochains i).X n at w
    have h : C.d n (n + 1) w.val = C.d n (n + 1) e - z.val := congrArg Subtype.val hw
    refine ⟨e - w.val, ?_, ?_⟩
    · change C.d n (n + 1) (e - w.val) = z.val
      rw [map_sub, h, sub_sub_cancel]
    · have t : (L.restrictNormalized i).f n w.val = 0 := w.property
      rw [map_sub, t, sub_zero]
      exact L.restrictNormalized_extendByZero i v
  · rintro ⟨u, hu, hr⟩
    refine ⟨⟨e - u, ?_⟩, Subtype.ext ?_⟩
    · change (L.restrictNormalized i).f n (e - u) = 0
      rw [map_sub, hr, sub_eq_zero]
      exact L.restrictNormalized_extendByZero i v
    · change L.normalizedCochains.d n (n + 1) (e - u) =
        L.normalizedCochains.d n (n + 1) e - z.val
      rw [map_sub, hu]

include hv in
/-- Vanishing of the relative cohomology group permits extension of
every compatible primitive with exact equality on the subcomplex. -/
theorem exists_restrictNormalized_primitive (h : IsZero (L.relativeCohomology i (n + 1))) :
    ∃ u : L.normalizedCochains.X n, L.normalizedCochains.d n (n + 1) u = z.val ∧
      (L.restrictNormalized i).f n u = v :=
  (L.relativePrimitiveObstruction_eq_zero_iff i z v hv).mp
    (ConcreteCategory.congr_hom (h.eq_zero_of_src (𝟙 _))
      (L.relativePrimitiveObstruction i z v hv))

/-- For a cocycle on the subcomplex the obstruction specializes to the connecting map. -/
theorem relativePrimitiveObstruction_zero (w : (L.pullback i).normalizedCocycles n) :
    L.relativePrimitiveObstruction i 0 w.val
      ((show (L.pullback i).normalizedCochains.d n (n + 1) w.val = 0 from w.property).trans
        (map_zero ((L.restrictNormalized i).f (n + 1)).hom).symm) =
      L.relativeδ i n ((L.pullback i).normalizedClass n w) := by
  symm
  exact L.relativeδ_normalizedClass i w (L.extendNormalizedByZero i w.val)
    (L.restrictNormalized_extendByZero i w.val) (L.relativeDefect i 0 w.val _) (sub_zero _)

end EtaleHomotopy.LocalSystem
