/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.Refinement
public import Nyll.EtaleHomotopy.Finiteness.Full
public import Nyll.EtaleHomotopy.Hypercover.Cofiltered
public import Mathlib.CategoryTheory.Filtered.Final

/-!
# Initiality over an ordinary scheme

For a noetherian scheme, consider a hypercover as a constant family in
the horizontal direction. Refinement at horizontal bound zero gives a
noetherian open subhypercover. On homotopy categories the inclusion of
noetherian hypercovers is consequently initial.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {S : Scheme.{u}}

/-- A family of hypercovers constant in the horizontal direction. -/
def Hypercover.constantFamily (V : Hypercover S) :
    SimplicialHypercover ((SimplicialObject.const _).obj S) where
  row _ := V
  map _ := V.toEtaleDiagram.id
  map_id _ _ := rfl
  map_comp _ _ _ := (Category.comp_id _).symm

/-- Every hypercover of a noetherian scheme admits a noetherian open
subhypercover. -/
theorem Hypercover.exists_noetherian [AlgebraicGeometry.IsNoetherian S] (V : Hypercover S) :
    ∃ (W : Hypercover S) (φ : W.Hom V (𝟙 S)), W.Noetherian ∧
      ∀ n, IsOpenImmersion (φ.app n trivial) := by
  obtain ⟨R⟩ := BoundedRefinement.exists_refinement
    (fun _ => inferInstanceAs (AlgebraicGeometry.IsNoetherian S)) V.constantFamily 0
  exact ⟨R.row 0, R.inclusion 0, R.noetherian 0, R.isOpenImmersion 0⟩

namespace NHR

variable (S) [AlgebraicGeometry.IsNoetherian S]

/-- Noetherian hypercovers suffice in the usual homotopy category of a scheme. -/
instance initial : (noetherianOrdinaryHypercover S).ι.Initial := by
  rw [ObjectProperty.initial_ι_iff_of_isCofilteredOrEmpty]
  rintro ⟨V⟩
  obtain ⟨W, φ, hw, _⟩ := V.exists_noetherian
  exact ⟨HR.obj W, hw, ⟨HR.map φ⟩⟩

instance : IsCofiltered (NHR S) :=
  (noetherianOrdinaryHypercover S).isCofiltered

end NHR

end EtaleHomotopy
