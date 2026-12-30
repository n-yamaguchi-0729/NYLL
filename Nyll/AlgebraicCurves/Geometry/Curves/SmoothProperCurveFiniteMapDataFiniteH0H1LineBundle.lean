/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapDataFiniteH0H1SectionsOf
import Nyll.SchemeTheory.Modules.Invertible.Invertible

/-! # Finiteness after twisting one restriction by an overlap unit -/

@[expose] public section

open CategoryTheory NeronModelInfra

universe u

namespace AlgebraicGeometry.SmoothProperCurve.FiniteMapData

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
    {ε : SchemeHomOver (𝟙 _) c} (F : FiniteMapData c ε)

local notation "𝒜" => F.twoAffineOpenCover.cover c

theorem finite_H0_H1_lineBundle (t : (𝒜).A01ˣ) :
    Module.Finite R (F.twoAffineOpenCover.lineBundleSections c t).H0 ∧
      Module.Finite R (F.twoAffineOpenCover.lineBundleSections c t).H1 := by
  have triv := (Scheme.Modules.IsInvertible.unit C).exists_trivialization
  obtain ⟨a, lift₀, kill₀⟩ :=
    restriction_at_coordinate (SheafOfModules.unit C.ringCatSheaf) triv F.isAffineOpen_V F.g
    inf_le_left ((inf_comm F.V F.U).trans F.inf_eq_basicOpen_g)
  obtain ⟨b, lift₁, kill₁⟩ :=
    restriction_at_coordinate (SheafOfModules.unit C.ringCatSheaf) triv F.isAffineOpen_U F.f
    inf_le_right ((inf_comm F.V F.U).trans F.inf_eq_basicOpen)
  refine F.finite_of_reciprocal_restrictions ((𝒜).lineBundle t) a b lift₀ ?_ kill₀ ?_
  · intro v
    obtain ⟨n, w, eq⟩ := lift₁ ((↑t⁻¹ : (𝒜).A01) * v)
    refine ⟨n, w, ?_⟩
    change (𝒜).ρ1 w = (𝒜).ρ1 F.f ^ n * ((↑t⁻¹ : (𝒜).A01) * v) at eq
    change (t : (𝒜).A01) * (𝒜).ρ1 w = (𝒜).ρ1 F.f ^ n * v
    rw [eq, mul_left_comm, ← mul_assoc (t : (𝒜).A01), Units.mul_inv, one_mul]
  · exact fun w hw => kill₁ w ((Units.mul_right_eq_zero t).mp hw)

end AlgebraicGeometry.SmoothProperCurve.FiniteMapData
