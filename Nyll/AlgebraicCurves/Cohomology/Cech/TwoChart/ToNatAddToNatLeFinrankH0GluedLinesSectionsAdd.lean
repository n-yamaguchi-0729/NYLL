/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.FinrankH0GluedLinesSections
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.FinrankH0SubFinrankH1GluedLinesSections

/-! # A node imposes at most one equation -/

public section

universe u
namespace TwoChartCech

theorem toNat_add_toNat_le_finrank_H0_gluedLinesSections_add
    (k : Type u) [Field k] {s : ℕ} (a b lam : Fin s → kˣ) (_ha : Function.Injective a) (n m : ℤ) :
    (n + 1).toNat + (m + 1).toNat ≤ Module.finrank k ↥(gluedLinesSections k a b lam n m).H0 +
      s := by
  have dim := Nodes.rank a b lam n m
  have cap := Submodule.finrank_le (LinearMap.range (Nodes.conditions a b lam n m))
  rw [Module.finrank_fin_fun] at cap
  omega

end TwoChartCech
