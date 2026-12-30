/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Grid.Characteristic
public import Nyll.EtaleHomotopy.Pro.Cohomology.Subdivision.Cover
public import Mathlib.Topology.Homotopy.Path

/-!
# Compactly parametrized maps out of a realization

To transpose a continuous family of maps out of a realization, test
continuity on each of its characteristic simplices. Thus a path in
the compact-open mapping space really gives a homotopy, even when
the realization itself is not locally compact.
-/

@[expose] public section

noncomputable section

open CategoryTheory ContinuousMap
open scoped Simplicial SSet unitInterval

universe u

namespace EtaleHomotopy.CW

open Grid Subdivision

variable {X : SSet.{u}} {Z : TopCat.{u}} {K : Type} [TopologicalSpace K]

/-- Continuity of a map out of a realization is detected on its simplices. -/
theorem continuous_of_point {f : |X| → Z}
    (h : ∀ n : ℕ, ∀ x : X _⦋n⦌, Continuous (f ∘ point x)) : Continuous f := by
  let F : Family X Z :=
    { app := fun x ↦ ⟨_, h _ x⟩
      natural := fun g x s ↦ congrArg f (point_map g x s) }
  have e : f = F.desc := by
    funext p
    obtain ⟨_, x, s, rfl⟩ := exists_point p
    exact (F.desc_point x s).symm
  rw [e]
  exact F.desc.hom.continuous

/-- Transpose a continuous family of maps out of a realization. -/
def transpose (F : C(K, C(|X|, Z))) : C(|X|, C(K, Z)) where
  toFun p := ⟨fun t ↦ F t p, by fun_prop⟩
  continuous_toFun := by
    apply continuous_of_point (Z := TopCat.of C(K, Z))
    intro n x
    have : T2Space (Simplex n) := (Convexity.StdSimplex.isEmbedding_toFun_comp_weights
      ℝ (Fin (n + 1))).t2Space
    let G := (compRightContinuousMap Z (point x)).comp F
    have hG : Continuous fun z : Simplex n × K ↦ G z.2 z.1 :=
      (G.continuous.comp continuous_snd).eval continuous_fst
    exact (ContinuousMap.curry ⟨_, hG⟩).continuous

/-- Reverse the arguments of a map into a space of paths. -/
def paths (F : C(|X|, C(I, Z))) : C(I, C(|X|, Z)) :=
  ContinuousMap.curry ⟨fun z ↦ F z.2 z.1, by fun_prop⟩

/-- A path between maps out of a realization gives a homotopy. -/
def homotopy {f g : C(|X|, Z)} (P : Path f g) : f.Homotopy g where
  toFun z := transpose P.toContinuousMap z.2 z.1
  continuous_toFun := by fun_prop
  map_zero_left x := congrArg (fun k : C(|X|, Z) ↦ k x) P.source
  map_one_left x := congrArg (fun k : C(|X|, Z) ↦ k x) P.target

/-- A homotopy gives a path in the mapping space. -/
def path {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f g : C(A, B)} (H : f.Homotopy g) : Path f g :=
  ⟨H.curry, ContinuousMap.ext H.map_zero_left, ContinuousMap.ext H.map_one_left⟩

end EtaleHomotopy.CW
