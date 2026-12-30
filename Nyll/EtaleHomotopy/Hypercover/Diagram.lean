/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# Augmented diagrams of étale schemes

Working with a set of degrees allows the same boundary construction to be
used for a full simplicial scheme and for its successive truncations.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

/-- All simplicial degrees. -/
abbrev allDegrees (_ : ℕ) : Prop := True

/-- The degrees strictly below `n`. The case `n = 0` is the empty truncation. -/
abbrev belowDegree (n i : ℕ) : Prop := i < n

/-- An augmented diagram of étale schemes over `X` on the indicated full subcategory of
the simplex category. Indexing by dimension makes restriction to fewer degrees reduce
definitionally. -/
structure EtaleDiagram (X : Scheme.{u}) (I : ℕ → Prop) where
  /-- The scheme in each degree. -/
  obj (n : ℕ) : I n → Scheme.{u}
  /-- The augmentation. -/
  π (n : ℕ) (hn : I n) : obj n hn ⟶ X
  /-- Each level is étale over the base. -/
  etale (n : ℕ) (hn : I n) : Etale (π n hn)
  /-- Contravariant action of simplex operators. -/
  map {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (hm : I m) (hn : I n) : obj n hn ⟶ obj m hm
  /-- The operators preserve the augmentation. -/
  map_π : ∀ {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (hm : I m) (hn : I n),
    map a hm hn ≫ π m hm = π n hn
  /-- Identities act trivially. -/
  map_id : ∀ (n : ℕ) (hn : I n), map (𝟙 ⦋n⦌) hn hn = 𝟙 _
  /-- Composites act contravariantly. -/
  map_comp : ∀ {l m n : ℕ} (a : ⦋l⦌ ⟶ ⦋m⦌) (b : ⦋m⦌ ⟶ ⦋n⦌) (hl : I l) (hm : I m)
    (hn : I n), map (a ≫ b) hl hn = map b hm hn ≫ map a hl hm

namespace EtaleDiagram

attribute [instance] etale
attribute [reassoc (attr := simp)] map_π
attribute [simp] map_id

variable {X Y Z : Scheme.{u}} {I J : ℕ → Prop}
  {U : EtaleDiagram X I} {V : EtaleDiagram Y I} {W : EtaleDiagram Z I}

/-- Restriction of a diagram to a smaller set of degrees. -/
def restrict (U : EtaleDiagram X I) (h : ∀ n, J n → I n) : EtaleDiagram X J where
  obj n hn := U.obj n (h n hn)
  π n hn := U.π n (h n hn)
  etale n hn := U.etale n (h n hn)
  map a hm hn := U.map a (h _ hm) (h _ hn)
  map_π a hm hn := U.map_π a (h _ hm) (h _ hn)
  map_id n hn := U.map_id n (h _ hn)
  map_comp a b hl hm hn := U.map_comp a b (h _ hl) (h _ hm) (h _ hn)

/-- A map of augmented diagrams over a fixed base morphism. -/
@[ext]
structure Hom (U : EtaleDiagram X I) (V : EtaleDiagram Y I) (f : X ⟶ Y) where
  /-- Maps on individual levels. -/
  app (n : ℕ) (hn : I n) : U.obj n hn ⟶ V.obj n hn
  /-- Compatibility with augmentation. -/
  w (n : ℕ) (hn : I n) : app n hn ≫ V.π n hn = U.π n hn ≫ f
  /-- Naturality for every simplex operator. -/
  naturality : ∀ {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (hm : I m) (hn : I n),
    U.map a hm hn ≫ app m hm = app n hn ≫ V.map a hm hn

attribute [reassoc (attr := simp)] Hom.w
attribute [reassoc] Hom.naturality

/-- The identity map of an augmented diagram. -/
def id (U : EtaleDiagram X I) : Hom U U (𝟙 X) where
  app _ _ := 𝟙 _
  w _ _ := by rw [Category.id_comp, Category.comp_id]
  naturality _ _ _ := by rw [Category.id_comp, Category.comp_id]

variable {f : X ⟶ Y} {g : Y ⟶ Z}

/-- Composition of maps of augmented diagrams. -/
def Hom.comp (φ : U.Hom V f) (ψ : V.Hom W g) : U.Hom W (f ≫ g) where
  app n hn := φ.app n hn ≫ ψ.app n hn
  w _ _ := by rw [Category.assoc, ψ.w, φ.w_assoc]
  naturality a hm hn := by
    rw [φ.naturality_assoc, ψ.naturality, Category.assoc]

/-- Change a base morphism by an equality, keeping the maps on levels. -/
def Hom.changeBase (φ : U.Hom V f) {f' : X ⟶ Y} (e : f = f') : U.Hom V f' where
  app := φ.app
  w n hn := (φ.w n hn).trans (congrArg _ e)
  naturality := φ.naturality

/-- Restrict a morphism to a smaller set of degrees. -/
def Hom.restrict (φ : U.Hom V f) (h : ∀ n, J n → I n) :
    (U.restrict h).Hom (V.restrict h) f where
  app n hn := φ.app n (h n hn)
  w n hn := φ.w n (h n hn)
  naturality a hm hn := φ.naturality a (h _ hm) (h _ hn)

/-- The constant diagram over a scheme. -/
def const (X : Scheme.{u}) (I : ℕ → Prop) : EtaleDiagram X I where
  obj _ _ := X
  π _ _ := 𝟙 X
  etale _ _ := inferInstance
  map _ _ _ := 𝟙 X
  map_π _ _ _ := Category.id_comp _
  map_id _ _ := rfl
  map_comp _ _ _ _ _ := (Category.id_comp _).symm

/-- The underlying simplicial scheme. -/
def simplicial (U : EtaleDiagram X allDegrees) : SimplicialObject Scheme.{u} where
  obj n := U.obj n.unop.len trivial
  map a := U.map a.unop trivial trivial
  map_id n := U.map_id n.unop.len trivial
  map_comp a b := U.map_comp b.unop a.unop trivial trivial trivial

/-- Augmentation to the constant simplicial scheme. -/
def augmentation (U : EtaleDiagram X allDegrees) :
    U.simplicial ⟶ (Functor.const _).obj X where
  app n := U.π n.unop.len trivial
  naturality a b g := by
    exact (U.map_π g.unop trivial trivial).trans (Category.comp_id _).symm

/-- The simplicial map underlying a map of full diagrams. -/
def Hom.simplicial {U : EtaleDiagram X allDegrees} {V : EtaleDiagram Y allDegrees}
    (φ : U.Hom V f) : U.simplicial ⟶ V.simplicial where
  app n := φ.app n.unop.len trivial
  naturality _ _ a := φ.naturality a.unop trivial trivial

end EtaleDiagram

end EtaleHomotopy
