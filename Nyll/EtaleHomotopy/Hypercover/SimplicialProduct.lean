/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.FiberProduct

/-!
# Products and special pullbacks over simplicial schemes

The fiber products are formed termwise. In particular any two hypercovers
of a simplicial scheme have a common refinement, the first assertion of
Friedlander's Proposition 3.4.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace SimplicialHypercover

variable {X Y : SimplicialObject Scheme.{u}} {U : SimplicialHypercover X}
  {V W : SimplicialHypercover Y} {f : X ⟶ Y}

/-- A morphism over a simplicial scheme map is special when each row is special. -/
def Hom.IsSpecial (φ : U.Hom W f) : Prop := ∀ s, (φ.app s).IsSpecial

/-- Transport of morphisms along equality of the simplicial base maps. -/
def Hom.changeBase (φ : U.Hom W f) {g : X ⟶ Y} (e : f = g) : U.Hom W g where
  app s := (φ.app s).changeBase (congrArg (·.app s) e)
  naturality := φ.naturality

variable (φ : U.Hom W f) (ψ : V.Hom W (𝟙 Y))

namespace Fiber

open EtaleDiagram

/-- Morphism of diagrams induced on the termwise fiber products by a base operator. -/
def operator {s t : SimplexCategoryᵒᵖ} (a : s ⟶ t) :
    (fiberProduct (φ.app s) (ψ.app s)).Hom (fiberProduct (φ.app t) (ψ.app t)) (X.map a) :=
  fiberLift (φ.app t) (ψ.app t)
    (((fiberFst (φ.app s) (ψ.app s)).comp (U.map a)).changeBase (Category.id_comp _))
    ((fiberSnd (φ.app s) (ψ.app s)).comp (V.map a)) (by
      intro n hn
      change ((fiberFst (φ.app s) (ψ.app s)).app n hn ≫ (U.map a).app n hn) ≫ _ =
        ((fiberSnd (φ.app s) (ψ.app s)).app n hn ≫ (V.map a).app n hn) ≫ _
      rw [Category.assoc, Category.assoc, φ.naturality, ψ.naturality,
        (isPullback_fiber (φ.app s) (ψ.app s) n hn).w_assoc])

@[reassoc (attr := simp)]
theorem operator_fst {s t : SimplexCategoryᵒᵖ} (a : s ⟶ t) (n : ℕ) :
    (operator φ ψ a).app n trivial ≫ (fiberFst (φ.app t) (ψ.app t)).app n trivial =
      (fiberFst (φ.app s) (ψ.app s)).app n trivial ≫ (U.map a).app n trivial :=
  fiberLift_fst _ _ _ _ _ _ _

@[reassoc (attr := simp)]
theorem operator_snd {s t : SimplexCategoryᵒᵖ} (a : s ⟶ t) (n : ℕ) :
    (operator φ ψ a).app n trivial ≫ (fiberSnd (φ.app t) (ψ.app t)).app n trivial =
      (fiberSnd (φ.app s) (ψ.app s)).app n trivial ≫ (V.map a).app n trivial :=
  fiberLift_snd _ _ _ _ _ _ _

/-- The identity acts trivially on fiber products. -/
theorem operator_id (s : SimplexCategoryᵒᵖ) (n : ℕ) :
    (operator φ ψ (𝟙 s)).app n trivial = 𝟙 _ := by
  apply EtaleDiagram.fiber_ext (φ.app s) (ψ.app s)
  · rw [Fiber.operator_fst, U.map_id, Category.comp_id, Category.id_comp]
  · rw [Fiber.operator_snd, V.map_id, Category.comp_id, Category.id_comp]

/-- Simplicial operators compose on fiber products. -/
theorem operator_comp {s t r : SimplexCategoryᵒᵖ} (a : s ⟶ t) (b : t ⟶ r) (n : ℕ) :
    (operator φ ψ (a ≫ b)).app n trivial =
      (operator φ ψ a).app n trivial ≫ (operator φ ψ b).app n trivial := by
  apply EtaleDiagram.fiber_ext (φ.app r) (ψ.app r)
  · rw [Fiber.operator_fst, Category.assoc, Fiber.operator_fst, Fiber.operator_fst_assoc,
        U.map_comp]
  · rw [Fiber.operator_snd, Category.assoc, Fiber.operator_snd, Fiber.operator_snd_assoc,
        V.map_comp]

end Fiber

variable (h : ψ.IsSpecial)

/-- The pullback of a special morphism of simplicial hypercovers. -/
def fiberProduct : SimplicialHypercover X where
  row s := Hypercover.fiberProduct (U := U.row s) (V := V.row s) (W := W.row s)
    (φ.app s) (ψ.app s) (h s)
  map a := Fiber.operator φ ψ a
  map_id s n := Fiber.operator_id φ ψ s n
  map_comp a b n := Fiber.operator_comp φ ψ a b n

/-- The first projection of a special pullback. -/
def fiberFst : (fiberProduct φ ψ h).Hom U (𝟙 X) where
  app s := EtaleDiagram.fiberFst (φ.app s) (ψ.app s)
  naturality a n := Fiber.operator_fst φ ψ a n

/-- The second projection of a special pullback. -/
def fiberSnd : (fiberProduct φ ψ h).Hom V f where
  app s := EtaleDiagram.fiberSnd (φ.app s) (ψ.app s)
  naturality a n := Fiber.operator_snd φ ψ a n

/-- The projection obtained by base change is special. -/
theorem isSpecial_fiberFst : (fiberFst φ ψ h).IsSpecial :=
  fun s => EtaleDiagram.isSpecial_fiberFst (φ.app s) (ψ.app s) (h s)

/-- The defining commutative square holds in every bidegree. -/
@[reassoc]
theorem fiber_condition (s : SimplexCategoryᵒᵖ) (n : ℕ) :
    ((fiberFst φ ψ h).app s).app n trivial ≫ (φ.app s).app n trivial =
      ((fiberSnd φ ψ h).app s).app n trivial ≫ (ψ.app s).app n trivial :=
  (EtaleDiagram.isPullback_fiber (φ.app s) (ψ.app s) n trivial).w

/-- The hypercover constant in the hypercover direction. -/
def const (X : SimplicialObject Scheme.{u}) : SimplicialHypercover X where
  row s := Hypercover.const (X.obj s)
  map a :=
    { app := fun _ _ => X.map a
      w := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      naturality := fun _ _ _ => (Category.id_comp _).trans (Category.comp_id _).symm }
  map_id s _ := X.map_id s
  map_comp a b _ := X.map_comp a b

/-- The natural morphism to the constant hypercover. -/
def toBase (U : SimplicialHypercover X) : U.Hom (const X) (𝟙 X) where
  app s := (U.row s).toBase
  naturality a n := (U.map a).w n trivial

/-- Every hypercover is special over the constant hypercover. -/
theorem isSpecial_toBase (U : SimplicialHypercover X) : U.toBase.IsSpecial :=
  fun s => (U.row s).isSpecial_toBase

/-- Product over the simplicial base. -/
def product (U V : SimplicialHypercover X) : SimplicialHypercover X :=
  fiberProduct U.toBase V.toBase V.isSpecial_toBase

/-- First projection of the product. -/
def fst (U V : SimplicialHypercover X) : (product U V).Hom U (𝟙 X) :=
  fiberFst U.toBase V.toBase V.isSpecial_toBase

/-- Second projection of the product. -/
def snd (U V : SimplicialHypercover X) : (product U V).Hom V (𝟙 X) :=
  fiberSnd U.toBase V.toBase V.isSpecial_toBase

end SimplicialHypercover

end EtaleHomotopy
