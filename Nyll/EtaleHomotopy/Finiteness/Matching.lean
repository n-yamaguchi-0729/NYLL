/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.LayerFamily
public import Nyll.EtaleHomotopy.Finiteness.FiniteLimits

/-!
# Noetherian matching schemes

The matching object of a finite truncation is a finite limit of étale
schemes over the base. The structural map is quasi-compact and
quasi-separated when the lower degrees are noetherian, since this pair
of properties is preserved by finite limits in the slice.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy.EtaleDiagram

variable {X : Scheme.{u}} {n : ℕ} (U : EtaleDiagram X (belowDegree n))

/-- All matching schemes formed from noetherian lower degrees are noetherian. -/
theorem isNoetherian_matching [AlgebraicGeometry.IsNoetherian X]
    (h : ∀ m (hm : m < n), AlgebraicGeometry.IsNoetherian (U.obj m hm)) :
    AlgebraicGeometry.IsNoetherian U.matching := by
  exact isNoetherian_limitOver U.matchingIsLimit
    (inferInstanceAs (Etale U.matchingπ)) (fun i => h i.dim i.lt)

end EtaleHomotopy.EtaleDiagram
