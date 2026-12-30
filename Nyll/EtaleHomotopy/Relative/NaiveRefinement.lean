/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.ClopenCover
public import Nyll.EtaleHomotopy.Relative.NaiveRestriction
public import Nyll.EtaleHomotopy.Relative.Refinement

/-!
# Prescribing an étale cover of a naive level

Extend the prescribed covering across the complementary components,
lift the marked geometric point, and refine the source hypercover only.
The resulting relative refinement has the required factorization on
the selected open.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.RelativeHypercover

variable {X Y A : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  {x : Spec (.of Ω) ⟶ X} {f : X ⟶ Y} [IsLocallyNoetherian Y]
  (t : Spec (.of Ω)) (U : RelativeHypercover x f) {n : ℕ}

/-- A prescribed étale covering of a selected level is dominated by a
relative refinement, preserving the marked geometric point. -/
theorem exists_naive_refinement_left (g : A ⟶ (U.naiveOpen t n : Scheme.{u}))
    [Etale g] [Surjective g] :
    ∃ (V : RelativeHypercover x f) (a : V ⟶ U) (p : (V.naiveOpen t n : Scheme.{u}) ⟶ A),
      p ≫ g = (naiveMap t a).app n trivial := by
  have h : IsClopen (Set.range (U.naiveOpen t n).ι) := by
    rw [Scheme.Opens.range_ι]
    exact U.isClopen_naiveOpen t n
  obtain ⟨Z, q, hq, hs, hl⟩ := exists_cover_of_clopen (U.naiveOpen t n).ι h g
  obtain ⟨w, hw⟩ := q.surjective (U.source.markedSimplex n default)
  obtain ⟨z, hz, _⟩ := Scheme.exists_fac_of_etale_of_isSepClosed q
    (U.source.markedSimplex n) w hw
  obtain ⟨W, a, b, hb, _⟩ := U.source.exists_refinement_at (n := n) q z hz
  let V := U.refineSource a
  let c : V ⟶ U := U.sourceMap a
  have e : ((V.naiveOpen t n).ι ≫ b) ≫ q = (naiveMap t c).app n trivial ≫
      (U.naiveOpen t n).ι :=
    (Category.assoc _ _ _).trans
      ((congrArg ((V.naiveOpen t n).ι ≫ ·) hb).trans (naiveMap_ι t c n).symm)
  obtain ⟨p, hp⟩ := hl _ _ _ e
  exact ⟨V, c, p, hp⟩

/-- The same factorization by morphisms of the small étale site. -/
theorem exists_naive_refinement {B : X.Etale} (g : B ⟶ (U.naiveDiagram t).levelOpen n)
    [hs : Surjective g.left] :
    ∃ (V : RelativeHypercover x f) (a : V ⟶ U) (p : (V.naiveDiagram t).levelOpen n ⟶ B),
      p ≫ g = (naiveMap t a).levels.app (op ⦋n⦌) := by
  have : Etale (g.left ≫ ((U.naiveDiagram t).levelOpen n).hom) := by
    have eq : g.left ≫ ((U.naiveDiagram t).levelOpen n).hom = B.hom := MorphismProperty.Over.w g
    rw [eq]
    exact B.prop
  have he : Etale g.left := Etale.of_comp _ ((U.naiveDiagram t).levelOpen n).hom
  obtain ⟨V, a, p, hp⟩ := @exists_naive_refinement_left X Y B.left Ω _ _ x f _ t U n g.left he hs
  have e : p ≫ B.hom = (V.naiveDiagram t).π n trivial := by
    have w : g.left ≫ (U.naiveDiagram t).π n trivial = B.hom := MorphismProperty.Over.w g
    erw [← w, ← Category.assoc, hp, EtaleDiagram.Hom.w, Category.comp_id]
  exact ⟨V, a, MorphismProperty.Over.homMk p e, MorphismProperty.Over.Hom.ext hp⟩

end EtaleHomotopy.RelativeHypercover
