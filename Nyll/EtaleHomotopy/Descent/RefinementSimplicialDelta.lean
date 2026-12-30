/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.RefinementSimplicialColimit
public import Nyll.EtaleHomotopy.Descent.RefinementSimplicialLift
public import Nyll.EtaleHomotopy.Descent.RefinementVanishing

/-!
# Hypercover δ-functor for a simplicial scheme

Each diagonal term lifts along a sheaf epimorphism after a suitable
special refinement. Thus the connecting morphisms for presheaves
descend to sheaves. The vanishing on injective sheaves makes the
resulting cohomological δ-functor universal.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X : SimplicialObject Scheme.{u}}

/-- A sheaf epimorphism allows lifting cochains after refinement. -/
theorem SimplicialHypercover.hasLifts_of_epi {F G : AbelianSheaf X} (η : F ⟶ G) [Epi η] :
    (presheafRefinementComplex X Ab.{u + 1}).HasLifts η.hom := by
  intro n U x
  obtain ⟨V, φ, y, _, hy⟩ := U.exists_special_section_lift η (op ⦋n⦌) n x
  exact ⟨V, φ, y, hy⟩

variable (X)

/-- The colimit over homotopy classes of simplicial hypercovers. -/
abbrev simplicialHypercoverCohomology (n : ℕ) : AbelianSheaf X ⥤ Ab.{u + 1} :=
  SimplicialHR.cohomologyAlong (𝟭 (SimplicialHR X)) n

/-- The presheaf cokernel of a sheaf epimorphism is acyclic for the
colimit of diagonal cohomology. -/
theorem simplicialHypercoverPresheafDelta_vanishes :
    RefinementDescent.Vanishes (sheafToPresheaf (etaleTopology X) Ab.{u + 1})
      (SimplicialHypercover.presheafRefinementComplex X Ab.{u + 1}).colimitDelta :=
  fun _ _ η _ n ↦ (SimplicialHypercover.hasLifts_of_epi η).isZero_cokernel n

/-- The cohomological δ-functor of the diagonal refinement complexes. -/
def simplicialHypercoverDelta : DeltaFunctor (AbelianSheaf X) Ab.{u + 1} :=
  (simplicialHypercoverPresheafDelta_vanishes X).restrict

theorem simplicialHypercoverDelta_functor (n : ℕ) :
    (simplicialHypercoverDelta X).functor n = simplicialHypercoverCohomology X n := rfl

instance : (simplicialHypercoverDelta X).IsUniversal :=
  DeltaFunctor.isUniversal_of_isZero_injective _ fun n I _ ↦
    SimplicialHR.cohomologyAlong_isZero (𝟭 (SimplicialHR X)) I n

end EtaleHomotopy
