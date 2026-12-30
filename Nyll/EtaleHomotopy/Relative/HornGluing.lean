/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.HornCharts

/-!
# Gluing continuous maps on a geometric horn

A family of simplex maps agreeing on common ordered subsimplices gives a
map from the geometric horn. Composing with the barycentric retraction
gives an extension to the full simplex.
-/

@[expose] public section

noncomputable section

open Convexity

namespace EtaleHomotopy.GeometricHorn

variable {n : ℕ} {i : Fin (n + 2)} {Y : Type*} [TopologicalSpace Y]

/-- Compatibility of continuous face maps on ordered subsimplices. -/
def Compatible (f : Face i → C(StdSimplex ℝ (Fin (n + 1)), Y)) : Prop :=
  ∀ (j k : Face i) (m : ℕ) (a b : Fin (m + 1) →o Fin (n + 1))
    (s : StdSimplex ℝ (Fin (m + 1))),
      j.val.succAboveOrderEmb.toOrderHom.comp a =
        k.val.succAboveOrderEmb.toOrderHom.comp b → f j (s.map a) = f k (s.map b)

namespace Compatible

variable {f : Face i → C(StdSimplex ℝ (Fin (n + 1)), Y)} (hf : Compatible f)

include hf in
/-- Compatible face maps give the same value at any point of overlap. -/
theorem eq_of_face_eq {j k : Face i} {s t : StdSimplex ℝ (Fin (n + 1))}
    (h : face j s = face k t) : f j s = f k t := by
  obtain ⟨m, a, b, w, e, rfl, rfl⟩ := exists_common_face h
  exact hf j k m a b w e

include hf in
/-- Existence of a well-defined value on the horn. -/
theorem exists_value (z : horn i) :
    ∃ y : Y, ∀ (j : Face i) (s : StdSimplex ℝ (Fin (n + 1))), face j s = z → y = f j s := by
  obtain ⟨k, t, rfl⟩ := exists_face z
  exact ⟨f k t, fun _ _ h => hf.eq_of_face_eq h.symm⟩

/-- Glue the compatible family to the geometric horn. -/
def glue : C(horn i, Y) where
  toFun z := (hf.exists_value z).choose
  continuous_toFun := by
    refine continuous_of_faces _ fun j => ?_
    have e : (fun z => (hf.exists_value z).choose) ∘ face j = f j :=
      funext fun s => (hf.exists_value _).choose_spec j s rfl
    rw [e]
    exact (f j).continuous

theorem glue_face (j : Face i) (s : StdSimplex ℝ (Fin (n + 1))) :
    hf.glue (face j s) = f j s :=
  (hf.exists_value _).choose_spec _ _ rfl

/-- Extend the glued map along the canonical retraction. -/
def extend : C(StdSimplex ℝ (Fin (n + 2)), Y) :=
  hf.glue.comp (retraction i)

theorem extend_face (j : Face i) (s : StdSimplex ℝ (Fin (n + 1))) :
    hf.extend (s.map j.val.succAbove) = f j s := by
  change hf.glue (retraction i (face j s).val) = _
  rw [retraction_val, glue_face]

end Compatible

end EtaleHomotopy.GeometricHorn
