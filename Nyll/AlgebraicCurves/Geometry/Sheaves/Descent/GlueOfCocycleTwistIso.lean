/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Nyll.SchemeTheory.Modules.Frames.FrameTransitions
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.Descent.GlueOfCocycle
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
public import Nyll.SchemeTheory.Modules.Descent.UnitCocycleTrivializations

public import Nyll.SchemeTheory.Modules.IsoAppEqISupEqTop

/-! # Changing frames by a family of units -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

open GlueOfCocycle

open _root_.AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsFrameOn_exists_isUnit_map_eq_mul_of_iso_tensorUnit.TwoChartCocycle
  (isFrameOn_unit_smul)

private theorem cancelFactor {R : Type u} [CommRing R] (a b c d : R) (h : a * d = 1) :
    a * b * c * d = c * b := by
  calc
    _ = a * d * (c * b) := by ac_rfl
    _ = _ := by rw [h, one_mul]

theorem exists_glueOfCocycle_twist_iso
    {X : Scheme.{u}} {ι : Type u} {U : ι → X.Opens} (hU : ⨆ i, U i = ⊤) (c :
      Scheme.Modules.UnitCocycle U)
    (h : ∀ i, Γ(X, U i)ˣ) :
    ∃ φ : Scheme.Modules.glueOfCocycle (c.twist h) ≅ Scheme.Modules.glueOfCocycle c,
      ∀ i, φ.hom.app (U i) (Scheme.Modules.glueFrame (c.twist h) i) =
        (↑(h i)⁻¹ : Γ(X, U i)) • Scheme.Modules.glueFrame c i := by
  refine exists_iso_of_cover_transitions (fun _ _ => True) (fun _ _ => Or.inl trivial)
    U hU (glueFrame (c.twist h)) (fun i => ((h i)⁻¹).val • glueFrame c i)
    (isFrameOn_glueFrame _) (fun i => isFrameOn_unit_smul (isFrameOn_glueFrame c i)
      _ (h i)⁻¹.isUnit) ?_
  intro i j _
  refine ⟨(c.twist h).u i j, (map_glueFrame_eq_smul _ i j).symm, ?_⟩
  rw [Scheme.Modules.map_smul, Scheme.Modules.map_smul, map_glueFrame_eq_smul, smul_smul, smul_smul]
  congr 1
  exact cancelFactor (rO inf_le_left (h i).val) (c.u i j) (rO inf_le_right ((h j)⁻¹).val)
    (rO inf_le_left ((h i)⁻¹).val) (by rw [← map_mul, Units.mul_inv, map_one])

end AlgebraicGeometry.Scheme.Modules
