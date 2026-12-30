/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Low.KanCoskeleton

/-!
# Lifting the lower skeleton of a simplex in a coskeleton

For a simplex two degrees above the cutoff, lift its retained faces
containing vertex zero. Fill one horn in each nonzero face, then use
these fillers as the faces of a final horn. Its filler agrees with
the original simplex one degree below the cutoff.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace EtaleHomotopy.Whitehead.Obstruction

open Coskeleton

variable {n N : ℕ} {Z : SSet.{u}}

private theorem cone_compatible (h : n ≤ N) (x : Δ[n + 2] ⟶ (SSet.cosk N).obj Z)
    (f : ∀ j : Fin (n + 3), j ≠ 0 → (Δ[n + 1] ⟶ Z))
    (hf : ∀ j hj (i : Fin (n + 2)), i ≠ 0 →
      stdSimplex.δ i ≫ f j hj ≫ (unit N).app Z =
        stdSimplex.δ i ≫ stdSimplex.δ j ≫ x) :
    horn.IsCompatible f := by
  rw [horn.isCompatible_iff]
  intro j k hj hk hjk
  apply (coskeleton_unit_simplex Z h).injective
  dsimp only
  have hj' : j.val ≠ 0 := fun e ↦ hj (Fin.ext e)
  have h₁ : k.pred (Fin.ne_zero_of_lt hjk) ≠ 0 := by
    intro he
    have ht : k.val - 1 = 0 := congrArg Fin.val he
    omega
  have h₂ : j.castPred (Fin.ne_last_of_lt hjk) ≠ 0 := fun he ↦ hj' (congrArg Fin.val he)
  rw [Category.assoc, Category.assoc, hf j hj _ h₁, hf k hk _ h₂]
  exact (stdSimplex.facePairComplIso_hom_ι'_assoc j k hjk x).symm.trans
    (stdSimplex.facePairComplIso_hom_ι_assoc j k hjk x)

variable [KanComplex Z]

private theorem exists_cone_face (x : Δ[n + 2] ⟶ (SSet.cosk (n + 1)).obj Z) :
    ∃ y : Δ[n + 2] ⟶ Z, ∀ j : Fin (n + 3), j ≠ 0 →
      stdSimplex.δ j ≫ y ≫ (unit (n + 1)).app Z = stdSimplex.δ j ≫ x := by
  choose f hf using fun j : Fin (n + 3) ↦
    (coskeleton_unit_simplex Z (le_refl (n + 1))).surjective (stdSimplex.δ j ≫ x)
  have h := cone_compatible (Nat.le_succ n) x (fun j _ ↦ f j) fun j _ i _ ↦
    congrArg (stdSimplex.δ i ≫ ·) (hf j)
  refine ⟨h.liftOfKanComplex, fun j hj ↦ ?_⟩
  exact (h.δ_liftOfKanComplex_assoc j hj _).trans (hf j)

private theorem exists_cone_simplex (x : Δ[n + 3] ⟶ (SSet.cosk (n + 1)).obj Z) :
    ∃ y : Δ[n + 3] ⟶ Z, ∀ j : Fin (n + 4), j ≠ 0 → ∀ i : Fin (n + 3), i ≠ 0 →
      stdSimplex.δ i ≫ stdSimplex.δ j ≫ y ≫ (unit (n + 1)).app Z =
        stdSimplex.δ i ≫ stdSimplex.δ j ≫ x := by
  choose f hf using fun j : Fin (n + 4) ↦ exists_cone_face (stdSimplex.δ j ≫ x)
  have h := cone_compatible (le_refl (n + 1)) x (fun j _ ↦ f j) fun j _ ↦ hf j
  refine ⟨h.liftOfKanComplex, fun j hj i hi ↦ ?_⟩
  rw [h.δ_liftOfKanComplex_assoc j hj]
  exact hf j i hi

private theorem exists_nonzero_factor {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n + 1⦌) (h : m < n) :
    ∃ j : Fin (n + 2), j ≠ 0 ∧ ∃ φ : ⦋m⦌ ⟶ ⦋n⦌, θ = φ ≫ SimplexCategory.δ j := by
  let x : Δ[n + 1] _⦋m⦌ := stdSimplex.objEquiv.{0}.symm θ
  have hx : x ∈ (horn (n + 1) 0).obj (op ⦋m⦌) := by
    rw [horn_obj_eq_univ _ _ (Nat.succ_lt_succ h)]
    exact Set.mem_univ _
  obtain ⟨j, hj, he⟩ := (mem_horn_iff_notMem_range x 0).mp hx
  exact ⟨j, hj, SimplexCategory.eq_comp_δ_of_not_surjective' θ j (not_exists.mp he)⟩

/-- A simplex two degrees above the cutoff admits a lift agreeing on all
simplices one degree below the cutoff. -/
theorem exists_cone_lift {k : ℕ} (x : (SSet.cosk (k + 2)).obj Z _⦋k + 4⦌) :
    ∃ y : Z _⦋k + 4⦌, ∀ θ : ⦋k + 1⦌ ⟶ ⦋k + 4⦌,
      ((unit (k + 2)).app Z).app _ (Z.map θ.op y) =
        ((SSet.cosk (k + 2)).obj Z).map θ.op x := by
  obtain ⟨y, hy⟩ := exists_cone_simplex (n := k + 1) (SSet.yonedaEquiv.symm x)
  refine ⟨SSet.yonedaEquiv y, fun θ ↦ ?_⟩
  obtain ⟨j, hj, φ, rfl⟩ := exists_nonzero_factor θ (by omega)
  obtain ⟨i, hi, ψ, rfl⟩ := exists_nonzero_factor φ (by omega)
  rw [yonedaEquiv_naturality, ← yonedaEquiv_comp, ← yonedaEquiv.apply_symm_apply x,
    yonedaEquiv_naturality, Functor.map_comp, Functor.map_comp]
  apply congrArg SSet.yonedaEquiv
  simp only [Category.assoc]
  exact congrArg (stdSimplex.map ψ ≫ ·) (hy j hj i hi)

end EtaleHomotopy.Whitehead.Obstruction
