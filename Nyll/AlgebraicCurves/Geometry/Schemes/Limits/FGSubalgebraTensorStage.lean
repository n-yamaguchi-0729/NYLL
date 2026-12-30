/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.TensorProduct.DirectLimitFG
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Order.DirectedInverseSystem
public import Nyll.SchemeTheory.Descent.FGSubalgebra

/-! # Finite stages after extending scalars

Naturality of tensor symmetry converts Mathlib's finite-stage criterion
on the left into one on the right, including descent of arbitrary equalities.
-/

@[expose] public section

noncomputable section

universe u
open TensorProduct

namespace AlgebraicGeometry.FGSubalgebra

variable (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]
  (Γ : Type u) [CommRing Γ] [Algebra k Γ]

/-- Tensor product at a finitely generated stage. -/
abbrev tensorStage (D : FGSubalgebra k A) := Γ ⊗[k] ↥D.val

/-- Extend a stage map by scalars. -/
abbrev extendStage {B : Type u} [CommRing B] [Algebra k B] {D : FGSubalgebra k A}
    (f : ↥D.val →ₐ[k] B) : tensorStage k A Γ D →ₐ[Γ] Γ ⊗[k] B :=
  Algebra.TensorProduct.map (.id Γ Γ) f

/-- Transition map induced by inclusion of stages. -/
abbrev tensorStageMap (D D' : FGSubalgebra k A) (h : D ≤ D') :
    tensorStage k A Γ D →ₐ[Γ] tensorStage k A Γ D' :=
  extendStage k A Γ (D := D) (Subalgebra.inclusion (show D.val ≤ D'.val from h))

/-- Canonical map from the stage to the ambient tensor product. -/
abbrev tensorStageToColimit (D : FGSubalgebra k A) : tensorStage k A Γ D →ₐ[Γ] Γ ⊗[k] A :=
  extendStage k A Γ (D := D) D.val.val

instance tensorStage_directedSystem : DirectedSystem (tensorStage k A Γ)
    (fun i j h => tensorStageMap k A Γ i j h) where
  map_self i x := by
    change Algebra.TensorProduct.map (.id Γ Γ) (.id k ↥i.val) x = x
    rw [Algebra.TensorProduct.map_id]
    rfl
  map_map {i j l} hij hjl x := by
    unfold tensorStageMap extendStage
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_id_comp]
    rfl

theorem tensorStageToColimit_comp (i j : FGSubalgebra k A) (h : i ≤ j) :
    (tensorStageToColimit k A Γ j).comp (tensorStageMap k A Γ i j h) =
      tensorStageToColimit k A Γ i := by
  unfold tensorStageToColimit tensorStageMap extendStage
  rw [← Algebra.TensorProduct.map_id_comp]
  rfl

theorem tensorStageToColimit_comm (D : FGSubalgebra k A) (u : ↥D.val ⊗[k] Γ) :
    tensorStageToColimit k A Γ D (TensorProduct.comm k _ _ u) =
      TensorProduct.comm k _ _ (D.val.val.toLinearMap.rTensor Γ u) :=
  LinearMap.lTensor_comm (N := Γ) D.val.val.toLinearMap u

theorem tensorStageMap_comm (D D' : FGSubalgebra k A) (h : D ≤ D') (u : ↥D.val ⊗[k] Γ) :
    tensorStageMap k A Γ D D' h (TensorProduct.comm k _ _ u) =
      TensorProduct.comm k _ _ ((Subalgebra.inclusion (show D.val ≤
        D'.val from h)).toLinearMap.rTensor Γ u) :=
  LinearMap.lTensor_comm (N := Γ)
    (Subalgebra.inclusion (show D.val ≤ D'.val from h)).toLinearMap u

theorem tensorStageToColimit_surj (b : Γ ⊗[k] A) :
    ∃ (D : FGSubalgebra k A) (x : tensorStage k A Γ D), tensorStageToColimit k A Γ D x = b := by
  obtain ⟨B, fg, u, e⟩ := TensorProduct.Algebra.exists_of_fg ((TensorProduct.comm k A Γ).symm b)
  exact ⟨⟨B, fg⟩, TensorProduct.comm k B Γ u, (tensorStageToColimit_comm k A Γ ⟨B, fg⟩ u).trans
    ((congrArg (TensorProduct.comm k A Γ) e).trans ((TensorProduct.comm k A Γ).apply_symm_apply b))⟩

theorem tensorStage_eventually_eq (D : FGSubalgebra k A) (x y : tensorStage k A Γ D)
    (e : tensorStageToColimit k A Γ D x = tensorStageToColimit k A Γ D y) :
    ∃ (E : FGSubalgebra k A) (h : D ≤ E), tensorStageMap k A Γ D E h x =
      tensorStageMap k A Γ D E h y := by
  have he := congrArg (TensorProduct.comm k Γ A) e
  change TensorProduct.comm k Γ A (D.val.val.toLinearMap.lTensor Γ x) =
    TensorProduct.comm k Γ A (D.val.val.toLinearMap.lTensor Γ y) at he
  rw [← LinearMap.rTensor_comm, ← LinearMap.rTensor_comm] at he
  obtain ⟨B, h, fg, hB⟩ := TensorProduct.Algebra.eq_of_fg_of_subtype_eq D.property he
  refine ⟨⟨B, fg⟩, h, (TensorProduct.comm k Γ B).injective ?_⟩
  rw [LinearMap.rTensor_comm, LinearMap.rTensor_comm] at hB
  exact hB

theorem tensorStageToColimit_zero (D : FGSubalgebra k A) (x : tensorStage k A Γ D)
    (hx : tensorStageToColimit k A Γ D x = 0) :
    ∃ (D' : FGSubalgebra k A) (h : D ≤ D'), tensorStageMap k A Γ D D' h x = 0 := by
  simpa only [map_zero] using
    tensorStage_eventually_eq k A Γ D x 0 (hx.trans (map_zero (tensorStageToColimit k A Γ D)).symm)

end AlgebraicGeometry.FGSubalgebra
end
