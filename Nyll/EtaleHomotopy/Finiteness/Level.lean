/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.Operations
public import Nyll.EtaleHomotopy.Finiteness.SmallOpens
public import Nyll.EtaleHomotopy.Descent.RefinementSpecial

/-!
# Noetherian refinements lifting a cover of one level

An étale cover of a noetherian level admits a noetherian open subcover.
The special refinement attached to that subcover uses only a finite
family of base changes in each vertical degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {S T : Scheme.{u}}

/-- Shrink the source of an étale covering of a noetherian scheme to a
noetherian open subcover. -/
theorem exists_noetherian_subcover [AlgebraicGeometry.IsNoetherian S]
    (p : T ⟶ S) [Etale p] [hp : Surjective p] :
    ∃ A : T.Opens, AlgebraicGeometry.IsNoetherian A.toScheme ∧ Surjective (A.ι ≫ p) := by
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have ht : Set.univ ⊆ p '' (Set.univ : Set T) := by
    intro x _
    obtain ⟨y, rfl⟩ := hp.surj x
    exact ⟨y, Set.mem_univ _, rfl⟩
  obtain ⟨V, hc, ho, _, hv⟩ := exists_compact_lifts p isCompact_univ isOpen_univ ht
  let A : T.Opens := ⟨V, ho⟩
  refine ⟨A, isNoetherian_open_of_compact A hc, ⟨fun x => ?_⟩⟩
  obtain ⟨y, hy, rfl⟩ := hv (Set.mem_univ x)
  have hr : y ∈ Set.range A.ι := (A.range_ι.symm ▸ hy)
  obtain ⟨z, rfl⟩ := hr
  exact ⟨z, rfl⟩

theorem Power.isNoetherian_obj {Y : Scheme.{u}} [AlgebraicGeometry.IsNoetherian S]
    [AlgebraicGeometry.IsNoetherian T] [AlgebraicGeometry.IsNoetherian Y]
    {J : Type} [Finite J] (f : J → (S ⟶ Y)) (p : T ⟶ Y) [Etale p] :
    AlgebraicGeometry.IsNoetherian (obj f p) := by
  let _ := Fintype.ofFinite J
  exact isNoetherian_limitOver (Wide.isLimitFan fun j => pullback.fst (f j) p)
    (inferInstanceAs (Etale (π f p))) (fun j => isNoetherian_pullback (f j.as) p)

namespace Hypercover.Noetherian

variable {U : Hypercover S} {n : ℕ}

/-- A noetherian special refinement with a chosen lift in one degree. -/
theorem exists_special_refinement_left (hu : U.Noetherian)
    (p : T ⟶ U.obj n trivial) [Etale p] [Surjective p] :
    ∃ (W : Hypercover S) (φ : W ⟶ U) (q : W.obj n trivial ⟶ T),
      W.Noetherian ∧ φ.down.IsSpecial ∧ q ≫ p = φ.down.app n trivial := by
  have := hu n
  obtain ⟨A, ha, hs⟩ := exists_noetherian_subcover p
  let ψ := LevelRefinement.projection U.toEtaleDiagram (A.ι ≫ p)
  have hψ : ψ.IsSpecial := LevelRefinement.isSpecial U.toEtaleDiagram (A.ι ≫ p)
  refine ⟨Hypercover.ofSpecial hψ, ⟨ψ⟩,
    LevelRefinement.proj U.toEtaleDiagram (A.ι ≫ p) (𝟙 ⦋n⦌) ≫ A.ι, ?_, hψ, ?_⟩
  · intro m
    have := hu m
    exact Power.isNoetherian_obj (LevelRefinement.operators (n := n) U.toEtaleDiagram m)
      (A.ι ≫ p)
  · erw [Category.assoc]
    exact LevelRefinement.proj_id_p U.toEtaleDiagram (A.ι ≫ p)

/-- A covering of any object represented by a level lifts after a
noetherian special refinement. -/
theorem exists_special_refinement (hu : U.Noetherian) {V : S.Etale}
    (p : V ⟶ U.levelOpen n) [Surjective p.left] :
    ∃ (W : Hypercover S) (φ : W ⟶ U) (q : W.levelOpen n ⟶ V),
      W.Noetherian ∧ φ.down.IsSpecial ∧ q ≫ p = φ.down.levels.app (op ⦋n⦌) := by
  obtain ⟨W, φ, q, hw, hφ, hq⟩ := hu.exists_special_refinement_left (n := n) p.left
  have h : q ≫ V.hom = W.π n trivial := by
    have w : p.left ≫ U.π n trivial = V.hom := MorphismProperty.Over.w p
    rw [← w, ← Category.assoc, hq, EtaleDiagram.Hom.w, Category.comp_id]
  exact ⟨W, φ, MorphismProperty.Over.homMk q h, hw, hφ, MorphismProperty.Over.Hom.ext hq⟩

end Hypercover.Noetherian

end EtaleHomotopy
