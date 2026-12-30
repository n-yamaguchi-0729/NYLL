/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.MatchingMap
public import Nyll.EtaleHomotopy.Hypercover.Marked
public import Nyll.EtaleHomotopy.Points.Lifting

/-!
# Rigid augmented diagrams and rigidity in all degrees

Friedlander, *Étale Homotopy of Simplicial Schemes*, Proposition 4.3.
The uniqueness assertion uses only rigidity of the comparison maps.
Compatibility of degeneracies with the markings is a separate property.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

/-- A truncated or full augmented diagram with a rigid covering of every matching
scheme. In particular the comparison in degree zero is a rigid cover of the base
up to the canonical isomorphism with the empty matching object. -/
structure RigidDiagram (P : PointFamily.{u}) (X : Scheme.{u}) (I : ℕ → Prop)
    [Downward I] extends EtaleDiagram X I where
  /-- The chosen rigid covering in each degree. -/
  cover (n : ℕ) (hn : I n) : RigidCover P (toEtaleDiagram.comparison n hn)

/-- Rigid hypercovers of an ordinary scheme. -/
abbrev RigidHypercover (P : PointFamily.{u}) (X : Scheme.{u}) := RigidDiagram P X allDegrees

namespace RigidDiagram

variable {P : PointFamily.{u}} {X Y Z : Scheme.{u}} {I J : ℕ → Prop} [Downward I] [Downward J]
  {U : RigidDiagram P X I} {V : RigidDiagram P Y I} {W : RigidDiagram P Z I}
  {f : X ⟶ Y} {g : Y ⟶ Z}

/-- Pointedness for the degeneracies. A degeneracy takes the distinguished point
of a component to the distinguished point of the component it meets. -/
def Pointed (U : RigidDiagram P X I) : Prop :=
  ∀ {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) [Epi a] (hm : I m) (hn : I n),
    (U.cover n hn).Preserves (U.cover m hm) (U.map a hm hn)

/-- A morphism of rigid diagrams over a specified map of bases. -/
@[ext]
structure Hom (U : RigidDiagram P X I) (V : RigidDiagram P Y I) (f : X ⟶ Y)
    extends U.toEtaleDiagram.Hom V.toEtaleDiagram f where
  /-- The maps preserve the points chosen by the rigid covers. -/
  preserves (n : ℕ) (hn : I n) : (U.cover n hn).Preserves (V.cover n hn) (toHom.app n hn)

/-- Each level map is a rigid map over the map induced on the matching schemes. -/
theorem Hom.isHom (φ : U.Hom V f) (n : ℕ) (hn : I n) :
    (U.cover n hn).IsHom (V.cover n hn) (φ.prior n hn).matchingMap (φ.app n hn) :=
  RigidCover.Preserves.isHom (φ.preserves n hn) (φ.comparison_naturality n hn)

/-- Uniqueness in any degree depends just on equality in the lower degrees. -/
theorem Hom.app_eq_of_lt (φ ψ : U.Hom V f) (n : ℕ) (hn : I n)
    (h : ∀ m (hm : m < n), φ.app m (Downward.lt hm hn) = ψ.app m (Downward.lt hm hn)) :
    φ.app n hn = ψ.app n hn := by
  have e : φ.prior n hn = ψ.prior n hn := by
    apply EtaleDiagram.Hom.ext
    funext m hm
    exact h m hm
  have a := φ.isHom n hn
  rw [e] at a
  exact a.unique (ψ.isHom n hn)

/-- The map on all levels is forced by the map of the bases. -/
theorem Hom.app_eq (φ ψ : U.Hom V f) (n : ℕ) (hn : I n) : φ.app n hn = ψ.app n hn := by
  induction n using Nat.strong_induction_on with
  | ind n ih => exact φ.app_eq_of_lt ψ n hn fun m hm => ih m hm _

instance : Subsingleton (U.Hom V f) where
  allEq φ ψ := by
    apply Hom.ext
    exact funext fun n => funext fun hn => φ.app_eq ψ n hn

/-- Identity over the identity map. -/
def id (U : RigidDiagram P X I) : U.Hom U (𝟙 X) where
  toHom := U.toEtaleDiagram.id
  preserves n hn := (U.cover n hn).preserves_id

/-- Composition over a composite of base maps. -/
def Hom.comp (φ : U.Hom V f) (ψ : V.Hom W g) : U.Hom W (f ≫ g) where
  toHom := φ.toHom.comp ψ.toHom
  preserves n hn := RigidCover.Preserves.comp (φ.preserves n hn) (ψ.preserves n hn)

/-- Transport over an equality of base maps without changing the maps on levels. -/
def Hom.changeBase (φ : U.Hom V f) {f' : X ⟶ Y} (e : f = f') : U.Hom V f' where
  toHom := φ.toHom.changeBase e
  preserves := φ.preserves

/-- Truncation of a rigid diagram. -/
def restrict (U : RigidDiagram P X I) (h : ∀ n, J n → I n) : RigidDiagram P X J where
  toEtaleDiagram := U.toEtaleDiagram.restrict h
  cover n hn := U.cover n (h n hn)

/-- Restriction of pointed degeneracies to a truncation. -/
theorem Pointed.restrict (hu : U.Pointed) (h : ∀ n, J n → I n) : (U.restrict h).Pointed :=
  fun a _ hm hn => hu a (h _ hm) (h _ hn)

/-- Truncation of a rigid morphism. -/
def Hom.restrict (φ : U.Hom V f) (h : ∀ n, J n → I n) :
    (U.restrict h).Hom (V.restrict h) f where
  toHom := φ.toHom.restrict h
  preserves n hn := φ.preserves n (h n hn)

/-- With enough test fields, the rigid maps onto the matching schemes are surjective. -/
theorem surjective_comparison (U : RigidDiagram P X I) (h : P.Covers X) (n : ℕ) (hn : I n) :
    Surjective (U.comparison n hn) :=
  (U.cover n hn).surjective (h.of_etale (U.prior n hn).matchingπ)

end RigidDiagram

end EtaleHomotopy
