/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.Restriction
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Normalized cochains on the simplicial cylinder

Cochains can be placed on the second end and extended to the cylinder
while vanishing at the first end. In degrees at least two every
normalized cochain automatically vanishes on every interval.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory SemiCartesianMonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy.LocalSystem

variable {X Y Z : SSet.{u}} (L : LocalSystem X Ab.{u}) {n : ℕ}

theorem restrictNormalized_id :
    L.restrictNormalized (𝟙 X) = 𝟙 L.normalizedCochains := by
  unfold restrictNormalized
  rw [L.pull_id]
  rfl

theorem restrictNormalized_comp (f : Z ⟶ Y) (g : Y ⟶ X) :
    L.restrictNormalized (f ≫ g) =
      L.restrictNormalized g ≫ (L.pullback g).restrictNormalized f := by
  unfold restrictNormalized
  rw [L.pull_comp]
  rfl

/-- There are no nonzero normalized cochains above the dimension of the space. -/
theorem normalizedCochain_eq_zero_of_dimension (d : ℕ) [X.HasDimensionLT d] (h : d ≤ n)
    (v : L.normalizedCochains.X n) : v = 0 := by
  refine L.normalizedEval_ext_of_nonDegenerate fun x hx ↦ ?_
  exact ((X.dim_lt_of_nonDegenerate ⟨x, hx⟩ d).not_ge h).elim

/-- In particular there is no extra cochain condition on the interval over a basepoint. -/
theorem restrictNormalized_edge (f : Δ[1] ⟶ X) (h : 2 ≤ n) (v : L.normalizedCochains.X n) :
    (L.restrictNormalized f).f n v = 0 :=
  (L.pullback f).normalizedCochain_eq_zero_of_dimension 2 h _

theorem restrictNormalized_fst₀ (v : L.normalizedCochains.X n) :
    ((L.pullback (fst X Δ[1])).restrictNormalized SSet.ι₀).f n
      ((L.restrictNormalized (fst X Δ[1])).f n v) = v :=
  ConcreteCategory.congr_hom (congrArg (fun k ↦ k.f n)
    ((L.restrictNormalized_comp SSet.ι₀ (fst X Δ[1])).symm.trans L.restrictNormalized_id)) v

theorem restrictNormalized_fst₁ (v : L.normalizedCochains.X n) :
    ((L.pullback (fst X Δ[1])).restrictNormalized SSet.ι₁).f n
      ((L.restrictNormalized (fst X Δ[1])).f n v) = v :=
  ConcreteCategory.congr_hom (congrArg (fun k ↦ k.f n)
    ((L.restrictNormalized_comp SSet.ι₁ (fst X Δ[1])).symm.trans L.restrictNormalized_id)) v

/-- Extend a cochain by zero off the last end of the cylinder. -/
def cylinderEndExtension (v : L.normalizedCochains.X n) :
    (L.pullback (fst X Δ[1])).normalizedCochains.X n := by
  let M := L.pullback (fst X Δ[1])
  let w := (L.restrictNormalized (fst X Δ[1])).f n v
  refine M.normalizedOfValues (fun x ↦
    if SSet.stdSimplex.asOrderHom x.2 0 = 1 then M.normalizedEval x w else 0) ?_
  intro x hx
  rw [M.normalizedEval_degenerate w x hx, ite_self]

theorem restrictNormalized_cylinderEndExtension₀ (v : L.normalizedCochains.X n) :
    ((L.pullback (fst X Δ[1])).restrictNormalized SSet.ι₀).f n
      (L.cylinderEndExtension v) = 0 := by
  let M := L.pullback (fst X Δ[1])
  apply L.normalizedEval_ext
  intro x
  refine (M.normalizedEval_pull SSet.ι₀ _ x).trans ?_
  rw [cylinderEndExtension, normalizedEval_ofValues]
  erw [SSet.ι₀_app_snd_apply x 0, ite_eq_right (by decide : (0 : Fin 2) ≠ 1)]
  exact (map_zero _).symm

theorem restrictNormalized_cylinderEndExtension₁ (v : L.normalizedCochains.X n) :
    ((L.pullback (fst X Δ[1])).restrictNormalized SSet.ι₁).f n
      (L.cylinderEndExtension v) = v := by
  let M := L.pullback (fst X Δ[1])
  apply L.normalizedEval_ext
  intro x
  refine (M.normalizedEval_pull SSet.ι₁ _ x).trans ?_
  rw [cylinderEndExtension, normalizedEval_ofValues]
  erw [SSet.ι₁_app_snd_apply x 0, ite_eq_left rfl]
  exact L.normalizedEval_pull (fst X Δ[1]) v (SSet.ι₁.app _ x)

end EtaleHomotopy.LocalSystem
