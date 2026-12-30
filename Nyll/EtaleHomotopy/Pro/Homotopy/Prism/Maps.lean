/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Prism.Charts

/-!
# Maps and endpoint inclusions of prisms

The geometric charts respect monotone maps in the base variable.
The two horizontal layers give the endpoints of the interval.
-/

@[expose] public section

open Convexity

namespace EtaleHomotopy.Prism

variable {m n k : ℕ}

/-- Change the base of a chart by a monotone map. -/
def baseChange (a : Fin n →o Fin k) (g : Fin (m + 1) →o Fin n × Fin 2) :
    Fin (m + 1) →o Fin k × Fin 2 where
  toFun i := (a (g i).1, (g i).2)
  monotone' _ _ h := ⟨a.monotone (g.monotone h).1, (g.monotone h).2⟩

/-- The induced map of prisms acts only on the base variable. -/
theorem chart_baseChange (a : Fin n →o Fin k) (g : Fin (m + 1) →o Fin n × Fin 2)
    (s : StdSimplex ℝ (Fin (m + 1))) :
    chart (baseChange a g) s = ((chart g s).1.map a, (chart g s).2) := by
  apply Prod.ext
  · change (s.map (baseChange a g)).map Prod.fst = ((s.map g).map Prod.fst).map a
    rw [StdSimplex.map_map, StdSimplex.map_map, StdSimplex.map_map]
    rfl
  · apply Subtype.ext
    change ((s.map (baseChange a g)).map Prod.snd).weights 1 =
      ((s.map g).map Prod.snd).weights 1
    rw [StdSimplex.map_map, StdSimplex.map_map]
    rfl

/-- The ordered chart of a horizontal face of the prism. -/
def layer (n : ℕ) (k : Fin 2) : Fin (n + 1) →o Fin (n + 1) × Fin 2 where
  toFun i := (i, k)
  monotone' _ _ h := ⟨h, le_rfl⟩

private theorem chart_layer (k : Fin 2) (s : StdSimplex ℝ (Fin (n + 1))) :
    (chart (layer n k) s).1 = s ∧
      (chart (layer n k) s).2.val = if (1 : Fin 2) = k then 1 else 0 := by
  constructor
  · change (s.map (layer n k)).map Prod.fst = s
    rw [StdSimplex.map_map]
    exact s.map_id
  · change ((s.map (layer n k)).map Prod.snd).weights 1 = _
    rw [StdSimplex.map_map]
    change (s.map (fun _ ↦ k)).weights 1 = _
    rw [StdSimplex.map_const, StdSimplex.weights_single, Finsupp.single_apply]

/-- The bottom face parametrizes the end at zero. -/
theorem chart_layer_zero (s : StdSimplex ℝ (Fin (n + 1))) :
    chart (layer n 0) s = (s, 0) :=
  Prod.ext (chart_layer 0 s).1 (Subtype.ext (chart_layer 0 s).2)

/-- The upper face parametrizes the end at one. -/
theorem chart_layer_one (s : StdSimplex ℝ (Fin (n + 1))) :
    chart (layer n 1) s = (s, 1) :=
  Prod.ext (chart_layer 1 s).1 (Subtype.ext (chart_layer 1 s).2)

end EtaleHomotopy.Prism
