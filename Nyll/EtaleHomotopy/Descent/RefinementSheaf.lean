/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.RefinementLift
public import Nyll.EtaleHomotopy.Descent.RefinementPresheaf
public import Nyll.EtaleHomotopy.Descent.RefinementRestriction
public import Nyll.EtaleHomotopy.Descent.RefinementSpecial
public import Nyll.EtaleHomotopy.Descent.RefinementVanishing

/-!
# The universal δ-functor of hypercover cohomology

For each epimorphism of sheaves a cochain lifts after a special refinement.
Consequently the presheaf cokernel has vanishing cohomology in every
degree. The long exact sequence on presheaves therefore restricts to
a long exact sequence on sheaves. Vanishing for injective coefficients
makes this δ-functor universal.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X : Scheme.{u}} {F G : LevelSheaf X}

/-- Any section in any degree lifts along a sheaf epimorphism on some
special refinement. -/
theorem Hypercover.exists_special_section_lift (U : Hypercover X) (η : F ⟶ G) [Epi η]
    (n : ℕ) (x : G.obj.obj (op (U.levelOpen n))) :
    ∃ (V : Hypercover X) (φ : V ⟶ U) (y : F.obj.obj (op (V.levelOpen n))),
      φ.down.IsSpecial ∧
      η.hom.app (op (V.levelOpen n)) y = G.obj.map (φ.down.levels.app (op ⦋n⦌)).op x := by
  obtain ⟨W, g, hg, s, hs⟩ := exists_etale_section_lift η x
  obtain ⟨V, φ, q, hφ, hq⟩ := U.exists_special_refinement g
  refine ⟨V, φ, F.obj.map q.op s, hφ, ?_⟩
  rw [NatTrans.naturality_apply, hs, ← G.obj.map_comp_apply, ← op_comp, hq]
  rfl

/-- Sheaf epimorphisms lift all hypercover cochains locally. -/
theorem Hypercover.hasLifts_of_epi (η : F ⟶ G) [Epi η] :
    (presheafRefinementComplex X Ab.{u + 1}).HasLifts η.hom := by
  intro n U x
  obtain ⟨V, φ, y, _, hy⟩ := U.exists_special_section_lift η n x
  exact ⟨V, φ, y, hy⟩

variable (X)

/-- The obstruction to exactness of the inclusion of abelian sheaves in
presheaves has zero hypercover cohomology in every degree. -/
theorem hypercoverPresheafDelta_vanishes :
    RefinementDescent.Vanishes (sheafToPresheaf X.smallEtaleTopology Ab.{u + 1})
      (hypercoverPresheafDelta X) :=
  fun _ _ η _ n ↦ (Hypercover.hasLifts_of_epi η).isZero_cokernel n

/-- The cohomological δ-functor on étale sheaves given by the filtered
colimit of cohomology of the alternating section complexes. -/
def hypercoverDelta : DeltaFunctor (LevelSheaf X) Ab.{u + 1} :=
  (hypercoverPresheafDelta_vanishes X).restrict

/-- The underlying functors compute hypercover cohomology with the
original refinement and coefficient maps. -/
theorem hypercoverDelta_functor (n : ℕ) :
    (hypercoverDelta X).functor n = hypercoverCohomology X n := rfl

/-- Injective acyclicity implies universality of hypercover cohomology. -/
instance : (hypercoverDelta X).IsUniversal :=
  DeltaFunctor.isUniversal_of_isZero_injective _ fun n I _ ↦ hypercoverCohomology_isZero I n

end EtaleHomotopy
