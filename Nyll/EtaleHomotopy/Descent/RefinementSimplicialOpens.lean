/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.BiOpens
public import Nyll.EtaleHomotopy.Hypercover.HomotopyCategory

/-!
# Diagonal étale opens and homotopies of simplicial hypercovers

On the diagonal, apply both simplex operators and use the vertical
homotopy at the corresponding row. The two naturality equations
give a homotopy in the simplicial étale category itself.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.SimplicialHypercover

open Bisimplicial

variable {X : SimplicialObject Scheme.{u}} {U V : SimplicialHypercover X}

/-- A refinement gives a two-variable morphism of étale opens. -/
def Hom.biOpens (φ : U.Hom V (𝟙 X)) : U.biOpens ⟶ V.biOpens where
  app s := Functor.whiskerRight (φ.app s).levels (levelInclusion X s)
  naturality _ _ a := by
    apply NatTrans.ext
    funext n
    exact EtaleOpen.hom_ext ((Category.comp_id a).trans (Category.id_comp a).symm)
      (φ.naturality a n.unop.len)

/-- The two-variable diagram of étale opens as a functor of hypercovers. -/
def biOpensFunctor (X : SimplicialObject Scheme.{u}) :
    SimplicialHypercover X ⥤ SimplicialObject (SimplicialObject (EtaleOpen X)) where
  obj := biOpens
  map φ := φ.down.biOpens
  map_id _ := by
    apply NatTrans.ext
    funext s
    apply NatTrans.ext
    funext n
    exact EtaleOpen.hom_ext rfl rfl
  map_comp _ _ := by
    apply NatTrans.ext
    funext s
    apply NatTrans.ext
    funext n
    exact EtaleOpen.hom_ext (Category.id_comp _).symm rfl

/-- The simplicial diagram of diagonal opens, functorial in refinements. -/
abbrev diagonalOpens (X : SimplicialObject Scheme.{u}) :
    SimplicialHypercover X ⥤ SimplicialObject (EtaleOpen X) :=
  biOpensFunctor X ⋙ diag _

variable {φ ψ : U.Hom V (𝟙 X)} (H : Homotopy φ ψ)

/-- An interval simplex acts on the corresponding diagonal term. -/
def Homotopy.diagonalApp (n : ℕ) (a : ⦋n⦌ ⟶ ⦋1⦌) :
    ((diag _).obj U.biOpens) _⦋n⦌ ⟶ ((diag _).obj V.biOpens) _⦋n⦌ :=
  (levelInclusion X (op ⦋n⦌)).map
    (MorphismProperty.Over.homMk (P := @Etale) (Q := ⊤)
      (A := (U.row (op ⦋n⦌)).levelOpen n) (B := (V.row (op ⦋n⦌)).levelOpen n)
      ((H.app (op ⦋n⦌)).app n a)
      (((H.app (op ⦋n⦌)).w n a).trans (Category.comp_id _)))

/-- Compatibility of the diagonal homotopy with both simplicial operators. -/
theorem Homotopy.diagonalApp_naturality {m n : ℕ} (b : ⦋m⦌ ⟶ ⦋n⦌) (a : ⦋n⦌ ⟶ ⦋1⦌) :
    ((diag _).obj U.biOpens).map b.op ≫ H.diagonalApp m (b ≫ a) =
      H.diagonalApp n a ≫ ((diag _).obj V.biOpens).map b.op := by
  refine EtaleOpen.hom_ext ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change ((U.map b.op).app n trivial ≫ (U.row (op ⦋m⦌)).map b trivial trivial) ≫
        (H.app (op ⦋m⦌)).app m (b ≫ a) =
      (H.app (op ⦋n⦌)).app n a ≫ (V.map b.op).app n trivial ≫
        (V.row (op ⦋m⦌)).map b trivial trivial
    rw [Category.assoc, EtaleDiagram.Homotopy.naturality, H.naturality_assoc]

/-- A homotopy of refinements gives a homotopy on diagonal étale opens. -/
def Homotopy.diagonalOpens :
    SimplicialObject.Homotopy ((diag _).map φ.biOpens) ((diag _).map ψ.biOpens) :=
  combinatorialHomotopyOfFamily H.diagonalApp H.diagonalApp_naturality
    (fun n ↦ EtaleOpen.hom_ext rfl ((H.app (op ⦋n⦌)).zero n))
    (fun n ↦ EtaleOpen.hom_ext rfl ((H.app (op ⦋n⦌)).one n))

end EtaleHomotopy.SimplicialHypercover
