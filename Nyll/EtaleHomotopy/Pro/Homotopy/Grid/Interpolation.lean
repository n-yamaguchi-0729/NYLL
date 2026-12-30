/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Grid.Evaluation
public import Nyll.EtaleHomotopy.Pro.Homotopy.Grid.Join
public import Nyll.EtaleHomotopy.Pro.Homotopy.Grid.Mesh

/-!
# A homotopy from each singular simplex to its edgewise subdivision

Interpolate in the *realized singular complex* using the ordered
concatenation of the original vertices and all grid vertices. The
result respects every simplicial operator, including degeneracies.
-/

@[expose] public section

noncomputable section

open CategoryTheory Convexity
open scoped Simplicial SSet unitInterval

universe u

namespace EtaleHomotopy.Grid

open Subdivision

variable {n m : ℕ} {Z W : TopCat.{u}} (r : ℕ) [NeZero r]

/-- Original vertices followed by grid vertices. -/
def vertices (n : ℕ) : Fin (n + 1) ⊕ₗ Tuple r n → Simplex n :=
  Sum.elim StdSimplex.single node ∘ ofLex

theorem vertices_map (f : Fin (n + 1) → Fin (m + 1)) :
    StdSimplex.map f ∘ vertices r n = vertices r m ∘ combine f (reindex f) := by
  funext i
  obtain ⟨a, rfl⟩ := (@toLex (Fin (n + 1) ⊕ Tuple r n)).surjective i
  cases a with
  | inl a => exact StdSimplex.map_single a f
  | inr a => exact node_map a f

variable (x : TopCat.toSSet.obj Z _⦋n⦌)

/-- On each singular simplex, move barycentric mass onto the grid. -/
def interpolate (s : Simplex n) (t : I) : |TopCat.toSSet.obj Z| :=
  evaluate x (vertices r n) (joinWeights s (weights r s) t)

theorem continuous_interpolate :
    Continuous (fun p : Simplex n × I ↦ interpolate r x p.1 p.2) :=
  (continuous_evaluate x _).comp (continuous_joinWeights continuous_fst
    ((continuous_weights r).comp continuous_fst) continuous_snd)

theorem interpolate_zero (s : Simplex n) : interpolate r x s 0 = point x s := by
  rw [interpolate, joinWeights_zero, ← evaluate_map x _ _ left left_mono]
  exact evaluate_single x s

theorem interpolate_one (s : Simplex n) :
    interpolate r x s 1 = evaluate x node (weights r s) := by
  rw [interpolate, joinWeights_one, ← evaluate_map x _ _ right right_mono]
  rfl

theorem interpolate_map (f : ⦋m⦌ ⟶ ⦋n⦌) (s : Simplex m) (t : I) :
    interpolate r ((TopCat.toSSet.obj Z).map f.op x) s t =
      interpolate r x (StdSimplex.map f s) t := by
  have hf : Monotone ⇑f := f.toOrderHom.monotone
  unfold interpolate
  rw [evaluate_restrict, vertices_map, evaluate_map_on x _ _ _
    (combine_mono_on _ _ t hf (reindex_mono hf s)), joinWeights_map, weights_map r s hf]

theorem interpolate_naturality (g : Z ⟶ W) (s : Simplex n) (t : I) :
    interpolate r ((TopCat.toSSet.map g).app _ x) s t =
      SSet.toTop.map (TopCat.toSSet.map g) (interpolate r x s t) :=
  evaluate_naturality x g _ _

end EtaleHomotopy.Grid
