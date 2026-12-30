/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Pi
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.DEqDComapSliceEq
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.UnitPullbackUnitPullbackSubMem
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.UnitPullbackComapIdApply
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.DUnitPullback
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Vanishing.HSuccEquivUnitPullbackId
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.AbelianSchemeBijectiveAlgebraMapSectionsPullback
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.OrderedAffineCoverCochainPullback
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.LinearMapApplyEqUnitPullback

import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatFamily.UnitSpreading

/-! # Detecting a Čech boundary on the two axes -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AlgebraicGeometry.OModulePresheaf

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}}

/-- Composition with a specified composite, allowing the cover witnesses
to be written using either description of the same scheme map. -/
theorem unitPullbackAlong (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k))
    (r : Z ⟶ Spec (.of k)) (a : X ⟶ Y) (b : Y ⟶ Z) {c : X ⟶ Z} (hc : a ≫ b = c)
    (U : X.OrderedAffineCover) (V : Y.OrderedAffineCover) (W : Z.OrderedAffineCover)
    (i : U.ι → V.ι) (j : V.ι → W.ι)
    (hi : ∀ x, U.U x ≤ a ⁻¹ᵁ V.U (i x)) (hj : ∀ y, V.U y ≤ b ⁻¹ᵁ W.U (j y))
    (h : ∀ x, U.U x ≤ c ⁻¹ᵁ W.U (j (i x)))
    (n : ℕ) (z : (unit r).cochain W n) :
    unitPullback (πX := p) a U V i hi n (unitPullback (πX := q) b V W j hj n z) =
      unitPullback (πX := p) c U W (j ∘ i) h n z := by
  subst c
  exact unitPullback_comp p q r a b U V W i j hi hj h n z

theorem closedUnitPullback (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k))
    (a : X ⟶ Y) (ha : a ≫ q = p) (U : X.OrderedAffineCover) (V : Y.OrderedAffineCover)
    (i : U.ι → V.ι) (hi : ∀ x, U.U x ≤ a ⁻¹ᵁ V.U (i x))
    (z : (unit q).cochain V 1) (hz : (unit q).d V 1 z = 0) :
    (unit p).d U 1 (unitPullback (πX := p) a U V i hi 1 z) = 0 := by
  obtain ⟨L, hL⟩ := exists_linearMap_apply_eq_unitPullback p q a ha U V i hi (1 + 1)
  rw [d_unitPullback p q, hz, ← hL, map_zero]

/-- Test exactness of the canonical restriction on any given affine refinement. -/
private theorem descendRestriction (p : X ⟶ Spec (.of k)) [IsSeparated p]
    (q : Y ⟶ Spec (.of k)) (a : X ⟶ Y) [IsClosedImmersion a] (ha : a ≫ q = p)
    (U : X.OrderedAffineCover) (V : Y.OrderedAffineCover)
    (i : U.ι → V.ι) (hi : ∀ x, U.U x ≤ a ⁻¹ᵁ V.U (i x))
    (z : (unit q).cochain V 1) (hz : (unit q).d V 1 z = 0)
    (boundary : unitPullback (πX := p) a U V i hi 1 z ∈ LinearMap.range ((unit p).d U 0)) :
    ∃ b : (unit p).cochain (V.preimage a) 0, (unit p).d (V.preimage a) 0 b = fun s =>
      (X.presheaf.map (homOfLE ((V.preimage_inter a s).le)).op).hom ((a.app (V.inter s)).hom
        (z s)) := by
  let W := V.preimage a
  have j : ∀ x : W.ι, W.U x ≤ a ⁻¹ᵁ V.U x := fun _ => le_rfl
  have k₁ : ∀ x, U.U x ≤ (𝟙 X) ⁻¹ᵁ W.U (i x) := hi
  let u := unitPullback (πX := p) a W V id j 1 z
  have hu : u ∈ LinearMap.ker ((unit p).d W (0 + 1)) :=
    closedUnitPullback p q a ha W V id j z hz
  obtain ⟨_, E, _, action⟩ := exists_HSucc_equiv_unitPullback_id_of_isSeparated p W U i k₁
  obtain ⟨_, eq⟩ := action 0 ⟨u, hu⟩
  have exactClass : (Submodule.Quotient.mk ⟨u, hu⟩ : (unit p).HSucc W 0) = 0 := by
    apply (E 0).map_eq_zero_iff.mp
    rw [eq, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    have comp := unitPullbackAlong p p q (𝟙 X) a (Category.id_comp a) U W V i id k₁ j hi 1 z
    exact (congrArg (fun c => c ∈ LinearMap.range ((unit p).d U 0)) comp).mpr boundary
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at exactClass
  obtain ⟨b, hb⟩ := exactClass
  exact ⟨b, hb.trans (funext (unitPullback_comap_id_apply p q a V j 1 z))⟩

end AlgebraicGeometry.OModulePresheaf

namespace GoodReductionJacobian.AbelianSchemePropertyBundle

open AlgebraicGeometry.OModulePresheaf

open Stacks.AlgebraicGeometry.ProperFlatGlobalSections in
theorem mem_range_d_zero_of_unitPullback_section_mem_range
    (k : Type u) [Field k] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of k))
    (hA : AbelianSchemePropertyBundle k f)
    (e : Spec (CommRingCat.of k) ⟶ A) (he : e ≫ f = 𝟙 _)
    (s₁ s₂ : A ⟶ pullback f f)
    (hs₁ : s₁ ≫ pullback.fst f f = 𝟙 A) (hs₁' : s₁ ≫ pullback.snd f f = f ≫ e)
    (hs₂ : s₂ ≫ pullback.fst f f = f ≫ e) (hs₂' : s₂ ≫ pullback.snd f f = 𝟙 A)
    (𝒲 : (pullback f f).OrderedAffineCover) (𝒱₁ 𝒱₂ : A.OrderedAffineCover)
    (lam₁ : 𝒱₁.ι → 𝒲.ι) (lam₂ : 𝒱₂.ι → 𝒲.ι)
    (hl₁ : ∀ v, 𝒱₁.U v ≤ s₁ ⁻¹ᵁ 𝒲.U (lam₁ v)) (hl₂ : ∀ v, 𝒱₂.U v ≤ s₂ ⁻¹ᵁ 𝒲.U (lam₂ v))
    (Z : (OModulePresheaf.unit (pullback.fst f f ≫ f)).cochain 𝒲 1)
    (hZ : (OModulePresheaf.unit (pullback.fst f f ≫ f)).d 𝒲 1 Z = 0)
    (h₁ : OModulePresheaf.unitPullback (πX := f) s₁ 𝒱₁ 𝒲 lam₁ hl₁ 1 Z ∈ LinearMap.range
      ((OModulePresheaf.unit f).d 𝒱₁ 0))
    (h₂ : OModulePresheaf.unitPullback (πX := f) s₂ 𝒱₂ 𝒲 lam₂ hl₂ 1 Z ∈ LinearMap.range
      ((OModulePresheaf.unit f).d 𝒱₂ 0)) :
    Z ∈ LinearMap.range ((OModulePresheaf.unit (pullback.fst f f ≫ f)).d 𝒲 0) := by
  have : IsProper f := hA.proper
  have : Smooth f := hA.smooth
  have : GeometricallyIntegral f := hA.geometricallyIntegral_of_commRing
  have hΓ :=
    bijective_globalRingHom_of_geometricallyIntegral f
  have axis (a : A ⟶ pullback f f) (p : pullback f f ⟶ A) [IsSeparated p]
      (h : a ≫ p = 𝟙 A) : IsClosedImmersion a := by
    have : IsClosedImmersion (a ≫ p) := h.symm ▸ (inferInstance : IsClosedImmersion (𝟙 A))
    exact IsClosedImmersion.of_comp a p
  have := axis s₁ _ hs₁
  have := axis s₂ _ hs₂'
  have left : s₁ ≫ pullback.fst f f ≫ f = f := by rw [← Category.assoc, hs₁, Category.id_comp]
  have right : s₂ ≫ pullback.fst f f ≫ f = f := by
    rw [pullback.condition, ← Category.assoc, hs₂', Category.id_comp]
  exact exists_d_eq_of_d_comap_slice_eq_of_bijective_algebraMap f f hΓ hΓ e he e he _ _
    (IsPullback.of_hasPullback f f) s₁ hs₁ hs₁' s₂ hs₂ hs₂' 𝒲 Z hZ
    (descendRestriction f _ s₁ left 𝒱₁ 𝒲 lam₁ hl₁ Z hZ h₁)
    (descendRestriction f _ s₂ right 𝒱₂ 𝒲 lam₂ hl₂ Z hZ h₂)

end GoodReductionJacobian.AbelianSchemePropertyBundle
