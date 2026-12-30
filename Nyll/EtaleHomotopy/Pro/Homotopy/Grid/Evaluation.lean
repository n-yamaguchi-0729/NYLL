/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Grid.Ordered
public import Nyll.EtaleHomotopy.Pro.Homotopy.Grid.Characteristic

/-!
# Evaluation of weighted ordered lists of vertices

The affine simplex on the ordered family followed by a given singular
simplex defines a point of the singular realization. Only the order
on the nonzero coordinates matters. This allows collapsed vertices
under degeneracy operators to be combined.
-/

@[expose] public section

noncomputable section

open CategoryTheory Convexity Opposite
open scoped Simplicial SSet

universe u

namespace EtaleHomotopy.Grid

open Subdivision

variable {A B : Type} [Fintype A] [LinearOrder A] [Nonempty A]
  [Fintype B] [LinearOrder B] [Nonempty B] {n m : ℕ} {Z W : TopCat.{u}}
  (x : TopCat.toSSet.obj Z _⦋n⦌)

/-- Evaluate an ordered family in a singular realization. -/
def evaluate (a : A → Simplex n) (w : StdSimplex ℝ A) : |TopCat.toSSet.obj Z| :=
  point (restrict x (span a)) (StdSimplex.map (order A).symm w)

@[fun_prop]
theorem continuous_evaluate (a : A → Simplex n) : Continuous (evaluate x a) :=
  (point _).continuous.comp (StdSimplex.continuous_map ℝ _)

theorem evaluate_map (a : B → Simplex n) (w : StdSimplex ℝ A)
    (f : A → B) (hf : Monotone f) :
    evaluate x (a ∘ f) w = evaluate x a (StdSimplex.map f w) := by
  unfold evaluate
  rw [span_comp a f hf, ← order_map w f hf]
  exact point_map (operator f hf) (restrict x (span a)) _

/-- Restrict the ordered list to the support of the weights. -/
theorem evaluate_active (a : A → Simplex n) (w : StdSimplex ℝ A) :
    evaluate x (a ∘ Subtype.val) (onActive w) = evaluate x a w := by
  rw [evaluate_map x a (onActive w) Subtype.val (fun _ _ h ↦ h), map_onActive]

/-- It suffices to respect the order of the entries having positive weight. -/
theorem evaluate_map_on (a : B → Simplex n) (w : StdSimplex ℝ A)
    (f : A → B) (hf : MonotoneOn f {i | w.weights i ≠ 0}) :
    evaluate x (a ∘ f) w = evaluate x a (StdSimplex.map f w) := by
  have h : Monotone (f ∘ (Subtype.val : Active w → A)) := fun i j hij ↦
    hf (Finsupp.mem_support_iff.mp i.property) (Finsupp.mem_support_iff.mp j.property) hij
  rw [← evaluate_active x (a ∘ f) w]
  exact (evaluate_map x a (onActive w) _ h).trans
    (congrArg (evaluate x a) ((StdSimplex.map_comp _ _ _).trans
      (congrArg (StdSimplex.map f) (map_onActive w))))

theorem evaluate_single (s : Simplex n) :
    evaluate x StdSimplex.single s = point x s := by
  let f := SimplexCategory.mkHom (order (Fin (n + 1))).toOrderHom
  have e : span (StdSimplex.single : Fin (n + 1) → Simplex n) = StdSimplex.affineMap f := by
    apply StdSimplex.affineMap_ext
    intro i
    rw [span_single]
    exact (StdSimplex.map_single i f).symm
  unfold evaluate
  rw [e]
  change point ((TopCat.toSSet.obj Z).map f.op x) _ = _
  rw [point_map, ← StdSimplex.map_comp]
  have eq : ⇑f ∘ ⇑(order (Fin (n + 1))).symm = id :=
    funext (order (Fin (n + 1))).apply_symm_apply
  rw [eq, StdSimplex.map_id]

/-- Evaluation commutes with restriction of the ambient singular simplex. -/
theorem evaluate_restrict (f : ⦋m⦌ ⟶ ⦋n⦌) (a : A → Simplex m) (w : StdSimplex ℝ A) :
    evaluate ((TopCat.toSSet.obj Z).map f.op x) a w =
      evaluate x (StdSimplex.map f ∘ a) w := by
  have e : span (StdSimplex.map f ∘ a) = (StdSimplex.affineMap f).comp (span a) := by
    apply StdSimplex.affineMap_ext
    intro i
    change span _ (.single i) = StdSimplex.map f (span a (.single i))
    rw [span_single, span_single]
    rfl
  unfold evaluate
  rw [e, restrict_comp]
  rfl

/-- Evaluation commutes with mapping the underlying space. -/
theorem evaluate_naturality (g : Z ⟶ W) (a : A → Simplex n) (w : StdSimplex ℝ A) :
    evaluate ((TopCat.toSSet.map g).app _ x) a w =
      SSet.toTop.map (TopCat.toSSet.map g) (evaluate x a w) := by
  unfold evaluate
  rw [restrict_map, point_naturality]

end EtaleHomotopy.Grid
