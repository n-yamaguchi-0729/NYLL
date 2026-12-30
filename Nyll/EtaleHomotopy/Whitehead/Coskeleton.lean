/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.HomotopyCategory
public import Nyll.EtaleHomotopy.Pro.Completion.Homotopy
public import Nyll.EtaleHomotopy.Pro.Completion.TowerFundamentalGroup

/-!
# Ordinary coskeleta on pointed simplicial homotopy classes

Both the ordinary coskeleton endofunctor and the unit descend to
the pointed cylinder quotient. In particular this construction
does not require a choice of representatives of a diagram.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory SemiCartesianMonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy.PointedSSet

open Coskeleton

variable {X Y : PointedSSet.{u}} {f g : X ⟶ Y} (n : ℕ)

/-- Applying the coskeleton to a cylinder homotopy fixes the marked vertex. -/
def Homotopy.coskeleton (H : Homotopy f g) :
    Homotopy ((pointed n).map f) ((pointed n).map g) where
  hom := homotopy n H.hom
  marked := by
    have := cylinder_truncation n X.right
    change (X.hom ≫ (unit n).app X.right) ▷ Δ[1] ≫
      extend n ((unit n).app X.right ▷ Δ[1]) (H.hom.h ≫ (unit n).app Y.right) =
        fst Δ[0] Δ[1] ≫ Y.hom ≫ (unit n).app Y.right
    rw [comp_whiskerRight, Category.assoc, comp_extend, ← Category.assoc,
      H.marked, Category.assoc]

namespace HomotopyCategory

/-- Coskeleton acting on pointed homotopy classes. -/
def coskeleton : HomotopyCategory.{u} ⥤ HomotopyCategory.{u} :=
  CategoryTheory.Quotient.lift _ (pointed n ⋙ quotient)
    (fun _ _ _ _ h ↦ (h.some.coskeleton n).quotient_eq)

theorem coskeleton_map (f : X ⟶ Y) :
    (coskeleton n).map (quotient.map f) = quotient.map ((pointed n).map f) := rfl

/-- The unit on pointed homotopy classes. -/
def toCoskeleton : 𝟭 HomotopyCategory.{u} ⟶ coskeleton n where
  app A := quotient.map ((pointedUnit n).app A.as)
  naturality A B a := by
    obtain ⟨f, rfl⟩ := quotient.map_surjective (X := A.as) (Y := B.as) a
    change quotient.map f ≫ quotient.map ((pointedUnit n).app B.as) =
      quotient.map ((pointedUnit n).app A.as) ≫ quotient.map ((pointed n).map f)
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg quotient.map ((pointedUnit n).naturality f)

end HomotopyCategory

end EtaleHomotopy.PointedSSet
