/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Prism.Charts

/-!
# Gluing singular simplices on the prism

Agreement on overlaps lets us descend a family to a continuous map from
the prism by gluing over finitely many compact charts.
-/

@[expose] public section

open Convexity

namespace EtaleHomotopy.Prism

namespace Family

variable {n m : ℕ} {Y : Type*} [TopologicalSpace Y] (F : Family (Fin n × Fin 2) Y)

/-- The value on a point is independent of its presentation. -/
theorem exists_value (z : StdSimplex ℝ (Fin n) × unitInterval) :
    ∃ y : Y, ∀ (m : ℕ) (g : Fin (m + 1) →o Fin n × Fin 2)
      (s : StdSimplex ℝ (Fin (m + 1))), chart g s = z → y = F.app g s := by
  obtain ⟨k, f, t, rfl⟩ := exists_chart z
  exact ⟨F.app f t, fun _ g s he ↦
    F.eq_of_map_eq f t g s ((chart_eq_iff f t g s).mp he.symm)⟩

/-- Continuity may be checked on the compact charts. -/
theorem continuous_of_charts
    (f : StdSimplex ℝ (Fin n) × unitInterval → Y)
    (h : ∀ (m : ℕ) (g : Fin (m + 1) →o Fin n × Fin 2), Continuous (f ∘ chart g)) :
    Continuous f := by
  obtain ⟨m, g, hg⟩ := finite_cover n
  rw [continuous_iff_isClosed]
  intro s hs
  have hf : f ⁻¹' s = ⋃ i, chart (g i) '' ((f ∘ chart (g i)) ⁻¹' s) := by
    refine Set.ext fun z ↦ ⟨?_, ?_⟩
    · intro hz
      obtain ⟨i, t, rfl⟩ := hg z
      exact Set.mem_iUnion.mpr ⟨i, t, hz, rfl⟩
    · intro hz
      obtain ⟨i, t, ht, rfl⟩ := Set.mem_iUnion.mp hz
      exact ht
  rw [hf]
  refine isClosed_iUnion_of_finite fun i ↦ ?_
  let : T2Space (StdSimplex ℝ (Fin n)) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  exact ((hs.preimage (h (m i) (g i))).isCompact.image (continuous_chart _)).isClosed

/-- Glue a compatible family of singular simplices to a continuous map
on the prism. -/
noncomputable def descend : C(StdSimplex ℝ (Fin n) × unitInterval, Y) where
  toFun z := (F.exists_value z).choose
  continuous_toFun := by
    apply continuous_of_charts
    intro m g
    refine (F.app g).continuous.congr fun s ↦ ?_
    exact ((F.exists_value _).choose_spec m g s rfl).symm

/-- The glued map has the given value on every chart. -/
theorem descend_chart (g : Fin (m + 1) →o Fin n × Fin 2)
    (s : StdSimplex ℝ (Fin (m + 1))) : F.descend (chart g s) = F.app g s :=
  (F.exists_value _).choose_spec m g s rfl

end Family

end EtaleHomotopy.Prism
