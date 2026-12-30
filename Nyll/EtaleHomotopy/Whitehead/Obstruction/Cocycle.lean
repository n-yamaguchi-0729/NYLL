/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Obstruction.Cochain
public import Nyll.EtaleHomotopy.Whitehead.Obstruction.Cone

/-!
# The universal obstruction is closed

On a simplex two degrees above the cutoff the cone construction gives
a genuine singular simplex on the lower skeleton. The obstruction
formula therefore expresses the pullback as a coboundary. Evaluation
on the identity simplex gives closedness.
-/

@[expose] public section

noncomputable section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace EtaleHomotopy.Whitehead.Obstruction

open Singular

variable {k : ℕ} {Z : TopCat.{u}}

theorem cochain_on_simplex (x : layer k Z _⦋k + 4⦌) :
    ∃ v : ((coefficients k Z).pullback (SSet.yonedaEquiv.symm x)).normalizedCochains.X (k + 2),
      ((coefficients k Z).restrictNormalized (SSet.yonedaEquiv.symm x)).f _ (cochain k Z) =
        ((coefficients k Z).pullback (SSet.yonedaEquiv.symm x)).normalizedCochains.d
          _ (k + 3) v := by
  obtain ⟨y, hy⟩ := exists_cone_lift (Z := S Z) x
  let f := SSet.yonedaEquiv.symm x
  let g := SSet.yonedaEquiv.symm y
  have h : ∀ t : Δ[k + 4] _⦋k + 1⦌, f.app _ t = (g ≫ includeSingular k Z).app _ t :=
    fun t ↦ (hy (stdSimplex.objEquiv t)).symm
  exact ⟨_, (cochain_iff f _ h).mpr fun t ↦ ⟨g.app _ t, rfl⟩⟩

private theorem pull_d_zero {X B : SSet.{u}} (L : LocalSystem X Ab.{u}) (f : B ⟶ X)
    {n : ℕ} (a : L.normalizedCochains.X (n + 1))
    (v : (L.pullback f).normalizedCochains.X n)
    (h : (L.restrictNormalized f).f _ a = (L.pullback f).normalizedCochains.d _ (n + 1) v) :
    (L.restrictNormalized f).f _ (L.normalizedCochains.d _ (n + 2) a) = 0 := by
  refine (ConcreteCategory.congr_hom
    ((L.restrictNormalized f).comm (n + 1) (n + 2)) a).symm.trans ?_
  change (L.pullback f).normalizedCochains.d _ _ ((L.restrictNormalized f).f _ a) = 0
  rw [h]
  exact ConcreteCategory.congr_hom
    ((L.pullback f).normalizedCochains.d_comp_d n (n + 1) (n + 2)) v

private theorem eq_zero_on_simplices {X : SSet.{u}} (L : LocalSystem X Ab.{u}) {n : ℕ}
    (v : L.normalizedCochains.X n)
    (h : ∀ x : X _⦋n⦌, (L.restrictNormalized (SSet.yonedaEquiv.symm x)).f _ v = 0) :
    v = 0 := by
  refine L.normalizedEval_ext fun x ↦ ?_
  rw [map_zero]
  let f := SSet.yonedaEquiv.symm x
  let t : Δ[n] _⦋n⦌ := SSet.yonedaEquiv (𝟙 _)
  have e : L.normalizedEval (f.app _ t) v = 0 :=
    (L.normalizedEval_pull f v t).symm.trans
      ((congrArg ((L.pullback f).normalizedEval t) (h x)).trans (map_zero _))
  have eq : f.app _ t = x := SSet.yonedaEquiv_symm_app_id x
  rw [eq] at e
  exact e

theorem d_cochain (k : ℕ) (Z : TopCat.{u}) :
    (coefficients k Z).normalizedCochains.d _ (k + 4) (cochain k Z) = 0 := by
  refine eq_zero_on_simplices _ _ fun x ↦ ?_
  obtain ⟨v, h⟩ := cochain_on_simplex x
  exact pull_d_zero _ _ _ v h

/-- The universal obstruction cocycle for lifting one stage of the singular tower. -/
def cocycle (k : ℕ) (Z : TopCat.{u}) : (coefficients k Z).normalizedCocycles (k + 3) :=
  ⟨cochain k Z, d_cochain k Z⟩

end EtaleHomotopy.Whitehead.Obstruction
