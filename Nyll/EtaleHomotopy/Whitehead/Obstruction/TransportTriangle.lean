/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Exchange.Simplex
public import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

/-!
# Parallel paths in the topological triangle

The concatenation of the edges from zero to one and from one to two
is homotopic to the diagonal, relative to endpoints. We will apply
this homotopy inside each singular triangle.
-/

@[expose] public section

noncomputable section

open CategoryTheory Convexity
open scoped Simplicial unitInterval

universe u

namespace EtaleHomotopy.Whitehead.Obstruction

private theorem triangle_homotopic {a b : StdSimplex ℝ (Fin 3)} (p q : Path a b) :
    p.Homotopic q := by
  let H (s : I × I) := convexCombPair (1 - s.1.val) s.1.val
    (sub_nonneg.mpr s.1.property.2) s.1.property.1 (sub_add_cancel _ _) (p s.2) (q s.2)
  refine ⟨{ toFun := H
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
    refine continuous_pi fun i ↦ ?_
    change Continuous fun s ↦ (H s).weights i
    simp only [H, StdSimplex.weights_convexCombPair, add_apply, smul_apply, smul_eq_mul]
    fun_prop
  · intro t
    apply StdSimplex.ext
    unfold H
    rw [StdSimplex.weights_convexCombPair, Set.Icc.coe_zero, sub_zero, one_smul,
      zero_smul, add_zero]
    rfl
  · intro t
    apply StdSimplex.ext
    unfold H
    rw [StdSimplex.weights_convexCombPair, Set.Icc.coe_one, sub_self, zero_smul,
      one_smul, zero_add]
    rfl
  · intro s t ht
    change H (s, t) = p t
    have h : q t = p t := by
      rcases ht with ht | ht
      · rw [ht, q.source, p.source]
      · rw [Set.mem_singleton_iff] at ht
        rw [ht, q.target, p.target]
    unfold H
    rw [h, convexCombPair_same]

/-- The path parametrizing a coface of the standard topological triangle. -/
def triangleSide (j : Fin 3) :
    Path (StdSimplex.single (SimplexCategory.δ j 0) : StdSimplex ℝ (Fin 3))
      (StdSimplex.single (SimplexCategory.δ j 1)) where
  toFun t := StdSimplex.map (SimplexCategory.δ j) (StdSimplex.homeomorphI.symm t)
  continuous_toFun := by fun_prop
  source' := by rw [← StdSimplex.homeomorphI_single_zero, Homeomorph.symm_apply_apply,
    StdSimplex.map_single]
  target' := by rw [← StdSimplex.homeomorphI_single_one, Homeomorph.symm_apply_apply,
    StdSimplex.map_single]

/-- Three paths parametrized by the corresponding faces of one triangle
satisfy composition up to homotopy relative to endpoints. -/
theorem triangleSide_comp {Z : TopCat.{u}} {a b c : Z}
    (f : C(StdSimplex ℝ (Fin 3), Z)) (p : Path a b) (q : Path b c) (r : Path a c)
    (hp : ∀ t, p t = f (triangleSide 2 t)) (hq : ∀ t, q t = f (triangleSide 0 t))
    (hr : ∀ t, r t = f (triangleSide 1 t)) : (p.trans q).Homotopic r := by
  let u : Path (StdSimplex.single 0 : StdSimplex ℝ (Fin 3)) (StdSimplex.single 2) :=
    (triangleSide 2).trans (triangleSide 0)
  let v := triangleSide 1
  have ha : a = f (StdSimplex.single 0) :=
    r.source.symm.trans ((hr 0).trans (congrArg f v.source))
  have hc : c = f (StdSimplex.single 2) :=
    r.target.symm.trans ((hr 1).trans (congrArg f v.target))
  have he : p.trans q = (u.map f.continuous).cast ha hc := by
    ext t
    change (p.trans q) t = f (((triangleSide 2).trans (triangleSide 0)) t)
    erw [Path.trans_apply, Path.trans_apply]
    split
    · exact hp _
    · exact hq _
  have hd : r = (v.map f.continuous).cast ha hc := by
    ext t
    exact hr t
  rw [he, hd]
  exact ((triangle_homotopic u v).map f).pathCast ha hc

end EtaleHomotopy.Whitehead.Obstruction
