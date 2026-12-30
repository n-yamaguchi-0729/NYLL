/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.Abel
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.OrderedAffineCoverCochainPullback
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.AbelianSchemeDEqUnitPullbackMulSubFstSubSnd
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineRefinement
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.LinearMapApplyEqUnitPullback
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.DUnitPullback
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.UnitPullbackUnitPullbackSubMem
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.DZeroEqUnitPullbackSubUnitPullback
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Vanishing.HSuccEquivUnitPullbackId

/-! # Inversion acts by minus one in degree one -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open AlgebraicGeometry.OModulePresheaf TopologicalSpace

namespace GoodReductionJacobian.AbelianSchemePropertyBundle

namespace CechAction

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
  {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
  {U : X.OrderedAffineCover} {V : Y.OrderedAffineCover}

theorem CechLift.pull_add (a : CechLift p q U V)
    (z w : (OModulePresheaf.unit q).cochain V 1) :
    a.pull (z + w) = a.pull z + a.pull w := by
  obtain ⟨L, h⟩ := exists_linearMap_apply_eq_unitPullback p q a.hom a.triangle U V a.idx a.sub 1
  unfold CechLift.pull
  rw [← h, map_add, h, h]

theorem CechLift.pull_boundary (a : CechLift p q U V)
    {z : (OModulePresheaf.unit q).cochain V 1}
    (hz : z ∈ LinearMap.range ((OModulePresheaf.unit q).d V 0)) :
    cl p U (a.pull z) = 0 := by
  obtain ⟨w, rfl⟩ := hz
  exact (vanishes _).mpr ⟨_, d_unitPullback p q a.hom U V a.idx a.sub 0 w⟩

/-- A lift of the identity reflects vanishing for cocycles. -/
theorem reflect [IsSeparated p] {W : X.OrderedAffineCover}
    (i : U.ι → W.ι) (hi : ∀ x, U.U x ≤ (𝟙 X) ⁻¹ᵁ W.U (i x))
    (z : (OModulePresheaf.unit p).cochain W 1)
    (hz : (OModulePresheaf.unit p).d W 1 z = 0)
    (h : cl p U (unitPullback (πX := p) (𝟙 X) U W i hi 1 z) = 0) :
    z ∈ LinearMap.range ((OModulePresheaf.unit p).d W 0) := by
  obtain ⟨_, E, _, action⟩ := exists_HSucc_equiv_unitPullback_id_of_isSeparated p W U i hi
  let t : LinearMap.ker ((OModulePresheaf.unit p).d W (0 + 1)) := ⟨z, hz⟩
  obtain ⟨_, ht⟩ := action 0 t
  have zero : (Submodule.Quotient.mk t : (OModulePresheaf.unit p).HSucc W 0) = 0 := by
    apply (E 0).map_eq_zero_iff.mp
    rw [ht, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    exact (vanishes _).mp h
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at zero
  exact zero

end CechAction

open CechAction

theorem exists_d_eq_unitPullback_inv_add_unitPullback_id_of_d_one_eq_zero
    (k : Type u) [Field k] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    (𝒦 𝒲 : A.OrderedAffineCover) (lam₁ lam₂ : 𝒲.ι → 𝒦.ι)
    (h₁ : ∀ w, 𝒲.U w ≤ (L.inv f ⟨𝟙 A, Category.id_comp f⟩).val ⁻¹ᵁ 𝒦.U (lam₁ w))
    (h₂ : ∀ w, 𝒲.U w ≤ (𝟙 A) ⁻¹ᵁ 𝒦.U (lam₂ w))
    (z : (OModulePresheaf.unit f).cochain 𝒦 1) (hz : (OModulePresheaf.unit f).d 𝒦 1 z = 0) :
    ∃ b : (OModulePresheaf.unit f).cochain 𝒲 0,
      (OModulePresheaf.unit f).d 𝒲 0 b =
        OModulePresheaf.unitPullback (πX := f) (L.inv f ⟨𝟙 A, Category.id_comp f⟩).val 𝒲 𝒦 lam₁ h₁ 1
          z +
          OModulePresheaf.unitPullback (πX := f) (𝟙 A) 𝒲 𝒦 lam₂ h₂ 1 z := by
  have : IsProper f := hA.proper
  have : CompactSpace A := QuasiCompact.compactSpace_of_compactSpace f
  let t := schemeHomOverId f
  let v := L.inv f t
  let δ := grid v t
  let a : CechLift f f 𝒲 𝒦 := ⟨v.val, v.property, lam₁, h₁⟩
  let b : CechLift f f 𝒲 𝒦 := ⟨𝟙 A, Category.id_comp f, lam₂, h₂⟩
  obtain ⟨P, i, j, l, hi, hj, hl⟩ :=
    Scheme.OrderedAffineCover.exists_refinement_pullback_fst_snd_of_isSeparated f 𝒦
      (productPoint L).val (productPoint L).property
  let x : CechLift (pullback.fst f f ≫ f) f P 𝒦 := ⟨pullback.fst f f, rfl, i, hi⟩
  let y : CechLift (pullback.fst f f ≫ f) f P 𝒦 :=
    ⟨pullback.snd f f, pullback.condition.symm, j, hj⟩
  let m : CechLift (pullback.fst f f ≫ f) f P 𝒦 :=
    ⟨(productPoint L).val, (productPoint L).property, l, hl⟩
  have primitive : m.pull z - x.pull z - y.pull z ∈
      LinearMap.range ((OModulePresheaf.unit (pullback.fst f f ≫ f)).d P 0) :=
    exists_d_eq_unitPullback_mul_sub_fst_sub_snd_of_d_one_eq_zero k f L hA 𝒦 P i j l hi hj hl z hz
  let D := fun w : 𝒲.ι × P.ι => 𝒲.U w.1 ⊓ δ ⁻¹ᵁ P.U w.2
  have cover : (⨆ w, D w) = ⊤ := by
    refine top_le_iff.mp fun s _ => ?_
    obtain ⟨r, hr⟩ := Opens.mem_iSup.mp (show s ∈ ⨆ w, 𝒲.U w by rw [𝒲.iSup_eq_top]; trivial)
    obtain ⟨u, hu⟩ := Opens.mem_iSup.mp (show δ s ∈ ⨆ w, P.U w by rw [P.iSup_eq_top]; trivial)
    exact Opens.mem_iSup.mpr ⟨(r, u), hr, hu⟩
  obtain ⟨V, r, sub⟩ := Scheme.OrderedAffineCover.exists_refining_opens D cover
  let graph : CechLift f (pullback.fst f f ≫ f) V P :=
    ⟨δ, grid_base v t, fun w => (r w).2, fun w => (sub w).trans inf_le_right⟩
  let ref : CechLift f f V 𝒲 :=
    ⟨𝟙 A, Category.id_comp f, fun w => (r w).1, fun w => (sub w).trans inf_le_left⟩
  have mul : (graph.comp m).hom = f ≫ (L.one (𝟙 _)).val :=
    (grid_mul L v t).trans ((congrArg Subtype.val (L.inv_mul_cancel f t)).trans (unit_val L))
  have fstEq : (graph.comp x).hom = (ref.comp a).hom :=
    (pullback.lift_fst _ _ _).trans (Category.id_comp v.val).symm
  have sndEq : (graph.comp y).hom = (ref.comp b).hom :=
    (pullback.lift_snd _ _ _).trans (Category.id_comp (𝟙 A)).symm
  have eq := graph.pull_boundary primitive
  rw [CechLift.pull_sub, CechLift.pull_sub, CechLift.pull_pull, CechLift.pull_pull,
    CechLift.pull_pull, map_sub, map_sub, (graph.comp m).constant _ mul hz,
    (graph.comp x).compare (ref.comp a) fstEq hz,
    (graph.comp y).compare (ref.comp b) sndEq hz, ← sub_add_eq_sub_sub,
    zero_sub, neg_eq_zero] at eq
  refine CechAction.reflect (p := f) (U := V) (W := 𝒲) ref.idx ref.sub (a.pull z + b.pull z) ?_ ?_
  · rw [map_add, a.closed hz, b.closed hz, add_zero]
  · change cl f V (ref.pull (a.pull z + b.pull z)) = 0
    rw [CechLift.pull_add, CechLift.pull_pull, CechLift.pull_pull, map_add]
    exact eq

end GoodReductionJacobian.AbelianSchemePropertyBundle
