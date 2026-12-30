/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.DegreeMap
public import Nyll.EtaleHomotopy.Hypercover.SectionBoundary

/-!
# Lifting along coextensions of surjections

For a lift over a geometric point, each coordinate on a proper face is
already prescribed by the boundary map. Surjectivity supplies all other
coordinates independently. This proves part (a) of Lemma 2.3.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.EtaleDiagram.DegreePower

variable {X S A B : Scheme.{u}} {p n : ℕ} (r : A ⟶ X) [Etale r]
  (b : S ⟶ ((degreePower p r).prior n trivial).matching)

/-- Read a coordinate on the boundary of a simplex. -/
def boundaryCoordinate (z : (∂Δ[n] : SSet.{u}) _⦋p⦌) : S ⟶ A :=
  (((degreePower p r).boundaryMap b).app (op ⦋p⦌) z).val ≫ proj r (𝟙 ⦋p⦌)

theorem boundaryCoordinate_map {m : ℕ} (c : ⦋p⦌ ⟶ ⦋m⦌) (d : ⦋m⦌ ⟶ ⦋n⦌)
    (hm : m < n) :
    boundaryCoordinate r b ((∂Δ[n] : SSet).map c.op (boundarySimplex d hm)) =
      (b ≫ ((degreePower p r).prior n trivial).face d hm) ≫ proj r c := by
  erw [boundaryCoordinate, ← section_naturality _ ((degreePower p r).boundaryMap b) c,
    boundaryMap_app, Category.assoc, map_proj, Category.id_comp]
  rfl

variable {P : PointFamily.{u}} {i : P.ι} (q : B ⟶ X) [Etale q]
  (g : A ⟶ B) [Etale g] [Surjective g] (h : g ≫ q = r ≫ 𝟙 X)

/-- One coordinate of a filling relative to a given simplex. -/
theorem exists_coordinate (b : P.spec i ⟶ ((degreePower p r).prior n trivial).matching)
    (y : P.spec i ⟶ (degreePower p q).obj n trivial)
    (e : b ≫ ((map p q r g h).prior n trivial).matchingMap =
      y ≫ (degreePower p q).comparison n trivial) (a : ⦋p⦌ ⟶ ⦋n⦌) :
    ∃ t : P.spec i ⟶ A, t ≫ g = y ≫ proj q a ∧
      ∀ (m : ℕ) (hm : m < n) (c : ⦋p⦌ ⟶ ⦋m⦌) (d : ⦋m⦌ ⟶ ⦋n⦌), c ≫ d = a →
        t = (b ≫ ((degreePower p r).prior n trivial).face d hm) ≫ proj r c := by
  by_cases ha : ∃ (m : ℕ) (_ : m < n) (c : ⦋p⦌ ⟶ ⦋m⦌) (d : ⦋m⦌ ⟶ ⦋n⦌), c ≫ d = a
  · obtain ⟨m, hm, c, d, rfl⟩ := ha
    refine ⟨(b ≫ ((degreePower p r).prior n trivial).face d hm) ≫ proj r c, ?_, ?_⟩
    · have he := congrArg (· ≫ ((degreePower p q).prior n trivial).face d hm) e
      rw [Category.assoc, Hom.matchingMap_face, ← Category.assoc, Category.assoc y,
        comparison_face] at he
      erw [Category.assoc, ← map_app_proj p q r g h, ← Category.assoc]
      exact (congrArg (· ≫ proj q c) he).trans ((Category.assoc _ _ _).trans
        (congrArg (y ≫ ·) (map_proj q d c)))
    · intro k hk c' d' eq
      rw [← boundaryCoordinate_map, ← boundaryCoordinate_map]
      exact congrArg (boundaryCoordinate r b) (Subtype.ext
        (congrArg SSet.stdSimplex.objEquiv.symm eq.symm))
  · obtain ⟨t, ht⟩ := exists_geometric_lift g (y ≫ proj q a)
    exact ⟨t, ht, fun m hm c d eq => (ha ⟨m, hm, c, d, eq⟩).elim⟩

variable (p)

/-- Coextension in any degree takes étale surjections to special maps. -/
theorem isSpecial_map : (map p q r g h).IsSpecial := by
  apply Hom.isSpecial_of_lift
  intro P i n hn b y e
  choose t ht hc using exists_coordinate r q g h b y e
  have hr (a : ⦋p⦌ ⟶ ⦋n⦌) : t a ≫ r = y ≫ (degreePower p q).π n trivial := by
    rw [← Category.comp_id r, ← h, ← Category.assoc, ht, Category.assoc, proj_q]
  let x := lift r (y ≫ (degreePower p q).π n trivial) t hr
  refine ⟨x, matching_ext ?_ ?_, hom_ext q ?_⟩
  · have he := congrArg (· ≫ ((degreePower p q).prior n trivial).matchingπ) e
    rw [Category.assoc, Hom.matchingMap_π, Category.comp_id, Category.assoc,
      comparison_π] at he
    rw [Category.assoc, comparison_π, he]
    exact lift_π _ _ _ _
  · intro m d hm
    rw [Category.assoc, comparison_face]
    apply hom_ext r
    intro c
    erw [Category.assoc, map_proj]
    exact (lift_proj r _ t hr _).trans (hc (c ≫ d) m hm c d rfl)
  · intro a
    rw [Category.assoc, map_app_proj]
    exact (lift_proj_assoc r _ t hr a g).trans (ht a)

end EtaleHomotopy.EtaleDiagram.DegreePower
