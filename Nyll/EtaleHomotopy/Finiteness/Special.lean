/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.Level
public import Nyll.EtaleHomotopy.Descent.RefinementSimplicialLift

/-!
# Noetherian special refinements in a prescribed bidegree

A noetherian special refinement of one row can be propagated to the
entire simplicial hypercover. Its coextension and the resulting pullback
are noetherian in every bidegree. This realizes a covering of a single
term without requiring noetherian subhypercovers of arbitrary simplicial
hypercovers.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.SimplicialHypercover.Noetherian

variable {X Y : SimplicialObject Scheme.{u}} {U : SimplicialHypercover X}
  {V W : SimplicialHypercover Y} {s : SimplexCategoryᵒᵖ} {n : ℕ}

theorem fiberProduct (hu : U.Noetherian) (hv : V.Noetherian) (hw : W.Noetherian)
    {f : X ⟶ Y} (φ : U.Hom W f) (ψ : V.Hom W (𝟙 Y)) (h : ψ.IsSpecial) :
    (SimplicialHypercover.fiberProduct φ ψ h).Noetherian :=
  fun t => (hu.row t).fiberProduct (hv.row t) (hw.row t) (φ.app t) (ψ.app t) (h t)

/-- Coextend a noetherian special map and pull it back along the unit
of row evaluation. -/
theorem exists_row_refinement (hb : NoetherianLevels X) (hu : U.Noetherian)
    {A : Hypercover (X.obj s)} (ha : A.Noetherian)
    (φ : A.Hom (U.row s) (𝟙 _)) (hφ : φ.IsSpecial) :
    ∃ (Z : SimplicialHypercover X) (f : Z.Hom U (𝟙 X)) (g : (Z.row s).Hom A (𝟙 _)),
      Z.Noetherian ∧ f.IsSpecial ∧
      ∀ n, g.app n trivial ≫ φ.app n trivial = (f.app s).app n trivial := by
  let a := Coextension.lift X s (U.row s) U (U.row s).toEtaleDiagram.id
  let b := Coextension.map (X := X) (s := s) φ
  have hs : b.IsSpecial := Coextension.isSpecial_map φ hφ
  let f := fiberFst a b hs
  let w := fiberSnd a b hs
  let g := ((w.app s).comp (Coextension.counit X s A)).changeBase (Category.id_comp _)
  refine ⟨SimplicialHypercover.fiberProduct a b hs, f, g,
    hu.fiberProduct (coextend hb s ha) (coextend hb s (hu.row s)) a b hs,
    isSpecial_fiberFst a b hs, fun m => ?_⟩
  have h₁ : (a.app s).app m trivial ≫ (Coextension.counit X s (U.row s)).app m trivial =
      𝟙 _ := Coextension.lift_counit X s (U.row s) U (U.row s).toEtaleDiagram.id m
  have h₂ : (b.app s).app m trivial ≫ (Coextension.counit X s (U.row s)).app m trivial =
      (Coextension.counit X s A).app m trivial ≫ φ.app m trivial :=
    Coextension.map_proj φ (𝟙 s) m
  change ((w.app s).app m trivial ≫ (Coextension.counit X s A).app m trivial) ≫ _ = _
  rw [Category.assoc, ← h₂, ← Category.assoc]
  exact (congrArg (· ≫ (Coextension.counit X s (U.row s)).app m trivial)
    (fiber_condition a b hs s m).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg ((f.app s).app m trivial ≫ ·) h₁).trans
        (Category.comp_id _)))

/-- An étale covering in one bidegree is realized by a noetherian
special refinement, simultaneously defined in every bidegree. -/
theorem exists_special_refinement (hb : NoetherianLevels X) (hu : U.Noetherian)
    {T : (X.obj s).Etale} (p : T ⟶ (U.row s).levelOpen n) [Surjective p.left] :
    ∃ (Z : SimplicialHypercover X) (f : Z ⟶ U) (q : (Z.row s).levelOpen n ⟶ T),
      Z.Noetherian ∧ f.down.IsSpecial ∧ q ≫ p = (f.down.app s).levels.app (op ⦋n⦌) := by
  obtain ⟨A, φ, q, ha, hφ, hq⟩ := (hu.row s).exists_special_refinement p
  obtain ⟨Z, f, g, hz, hf, hg⟩ := hu.exists_row_refinement hb ha φ.down hφ
  refine ⟨Z, ⟨f⟩, g.levels.app (op ⦋n⦌) ≫ q, hz, hf, ?_⟩
  erw [Category.assoc, hq]
  exact MorphismProperty.Over.Hom.ext (hg n)

end EtaleHomotopy.SimplicialHypercover.Noetherian
