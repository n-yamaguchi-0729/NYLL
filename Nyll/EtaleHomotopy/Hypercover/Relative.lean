/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Ordinary

/-!
# Relative matching objects and special maps

Friedlander, *Étale homotopy of simplicial schemes*, proof of Proposition 3.4.
A map is special when every boundary in the source can be filled over a
specified filling of its image. We test this condition on geometric points.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X Y : Scheme.{u}}

/-- Lift a geometric point through an étale surjection, keeping the test field fixed. -/
theorem exists_geometric_lift (p : X ⟶ Y) [Etale p] [Surjective p]
    {P : PointFamily.{u}} {i : P.ι} (y : P.spec i ⟶ Y) :
    ∃ x : P.spec i ⟶ X, x ≫ p = y := by
  obtain ⟨x, hx⟩ := p.surjective (y (P.pt i))
  obtain ⟨t, ht, _⟩ := PointFamily.exists_lift_at p y x hx
  exact ⟨t, ht⟩

/-- Geometric points detect surjectivity, allowing all small test families. -/
theorem surjective_of_geometric_lift (p : X ⟶ Y)
    (h : ∀ (P : PointFamily.{u}) (i : P.ι) (y : P.spec i ⟶ Y), ∃ x, x ≫ p = y) :
    Surjective p := by
  let Y' := fun _ : PUnit.{u + 1} => Y
  apply (PointFamily.covers_ofSchemes Y' PUnit.unit).surjective_of_map p
  rintro ⟨i, y⟩
  obtain ⟨x, hx⟩ := h _ i y
  exact ⟨⟨i, x⟩, congrArg (Sigma.mk i) hx⟩

namespace EtaleDiagram.Hom

variable {I : ℕ → Prop} [Downward I] {U : EtaleDiagram X I}
  {V : EtaleDiagram Y I} {f : X ⟶ Y} (φ : U.Hom V f)

/-- The relative matching scheme of a morphism of augmented étale diagrams. -/
abbrev relativeMatching (n : ℕ) (hn : I n) : Scheme.{u} :=
  pullback (φ.prior n hn).matchingMap (V.comparison n hn)

/-- The projection of the relative matching scheme to the boundary in the source. -/
abbrev relativeFst (n : ℕ) (hn : I n) : φ.relativeMatching n hn ⟶ (U.prior n hn).matching :=
  pullback.fst _ _

/-- The projection of the relative matching scheme to the simplex in the target. -/
abbrev relativeSnd (n : ℕ) (hn : I n) : φ.relativeMatching n hn ⟶ V.obj n hn :=
  pullback.snd _ _

/-- The comparison into the relative matching scheme. -/
def relativeComparison (n : ℕ) (hn : I n) : U.obj n hn ⟶ φ.relativeMatching n hn :=
  pullback.lift (U.comparison n hn) (φ.app n hn) (φ.comparison_naturality n hn).symm

@[reassoc (attr := simp)]
theorem relativeComparison_fst (n : ℕ) (hn : I n) :
    φ.relativeComparison n hn ≫ φ.relativeFst n hn = U.comparison n hn :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem relativeComparison_snd (n : ℕ) (hn : I n) :
    φ.relativeComparison n hn ≫ φ.relativeSnd n hn = φ.app n hn :=
  pullback.lift_snd _ _ _

instance (n : ℕ) (hn : I n) : Etale (φ.relativeComparison n hn) := by
  have : Etale (φ.relativeComparison n hn ≫ φ.relativeFst n hn) := by
    rw [relativeComparison_fst]
    infer_instance
  exact Etale.of_comp _ (φ.relativeFst n hn)

/-- In a special map the relative comparisons are surjective in all degrees. -/
def IsSpecial : Prop := ∀ n hn, Surjective (φ.relativeComparison n hn)

variable {φ}

/-- Special maps lift geometric simplices with prescribed boundary and image. -/
theorem IsSpecial.exists_lift (h : φ.IsSpecial) {P : PointFamily.{u}} {i : P.ι}
    {n : ℕ} {hn : I n} (b : P.spec i ⟶ (U.prior n hn).matching) (y : P.spec i ⟶ V.obj n hn)
    (e : b ≫ (φ.prior n hn).matchingMap = y ≫ V.comparison n hn) :
    ∃ x : P.spec i ⟶ U.obj n hn, x ≫ U.comparison n hn = b ∧ x ≫ φ.app n hn = y := by
  have := h n hn
  obtain ⟨x, hx⟩ := exists_geometric_lift (φ.relativeComparison n hn) (pullback.lift b y e)
  refine ⟨x, ?_, ?_⟩
  · rw [← φ.relativeComparison_fst, ← Category.assoc, hx]
    exact pullback.lift_fst _ _ _
  · rw [← φ.relativeComparison_snd, ← Category.assoc, hx]
    exact pullback.lift_snd _ _ _

/-- To prove specialness it suffices to lift geometric simplices with prescribed boundary. -/
theorem isSpecial_of_lift
    (h : ∀ (P : PointFamily.{u}) (i : P.ι) (n : ℕ) (hn : I n)
      (b : P.spec i ⟶ (U.prior n hn).matching) (y : P.spec i ⟶ V.obj n hn),
        b ≫ (φ.prior n hn).matchingMap = y ≫ V.comparison n hn →
          ∃ x, x ≫ U.comparison n hn = b ∧ x ≫ φ.app n hn = y) : φ.IsSpecial := by
  intro n hn
  apply surjective_of_geometric_lift
  intro P i z
  obtain ⟨x, hb, hy⟩ := h P i n hn (z ≫ φ.relativeFst n hn) (z ≫ φ.relativeSnd n hn)
    (by rw [Category.assoc, Category.assoc, pullback.condition])
  refine ⟨x, pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, relativeComparison_fst, hb]
  · rw [Category.assoc, relativeComparison_snd, hy]

end EtaleDiagram.Hom

end EtaleHomotopy
