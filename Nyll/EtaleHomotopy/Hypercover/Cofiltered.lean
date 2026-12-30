/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.HomotopyCategory
public import Nyll.EtaleHomotopy.Hypercover.SimplicialEqualizer
public import Mathlib.CategoryTheory.Filtered.Basic

/-!
# Cofilteredness of the homotopy category of hypercovers

Friedlander, *Étale homotopy of simplicial schemes*, Proposition 3.4.
Products give common refinements. Homotopy equalizers give equalizers
after passage to homotopy classes. This applies to both schemes and
simplicial schemes.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace HR

/-- Homotopy classes of maps between hypercovers of a scheme form a
cofiltered category. -/
instance (X : Scheme.{u}) : IsCofiltered (HR X) where
  nonempty := ⟨obj (Hypercover.const X)⟩
  cone_objs U V := ⟨obj (U.as.product V.as), map (U.as.fst V.as), map (U.as.snd V.as), trivial⟩
  cone_maps U V f g := by
    obtain ⟨φ, rfl⟩ := map_surjective U.as V.as f
    obtain ⟨ψ, rfl⟩ := map_surjective U.as V.as g
    obtain ⟨W, h, _, ⟨H⟩⟩ := Hypercover.exists_special_homotopy_equalizer φ ψ
    refine ⟨obj W, map h, ?_⟩
    rw [← map_comp, ← map_comp]
    exact map_eq_of_homotopy (H.changeBase (Category.id_comp _))

end HR

namespace SimplicialHR

/-- The homotopy category of hypercovers over any simplicial scheme is cofiltered. -/
instance (X : SimplicialObject Scheme.{u}) : IsCofiltered (SimplicialHR X) where
  nonempty := ⟨obj (SimplicialHypercover.const X)⟩
  cone_objs U V := ⟨obj (U.as.product V.as), map (U.as.fst V.as), map (U.as.snd V.as), trivial⟩
  cone_maps U V f g := by
    obtain ⟨φ, rfl⟩ := map_surjective U.as V.as f
    obtain ⟨ψ, rfl⟩ := map_surjective U.as V.as g
    obtain ⟨W, h, _, ⟨H⟩⟩ := SimplicialHypercover.exists_special_homotopy_equalizer φ ψ
    refine ⟨obj W, map h, ?_⟩
    rw [← map_comp, ← map_comp]
    exact map_eq_of_homotopy (H.changeBase (Category.id_comp _))

end SimplicialHR

end EtaleHomotopy
