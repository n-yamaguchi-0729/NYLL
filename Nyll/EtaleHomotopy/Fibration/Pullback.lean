/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.PointedBaseChange
public import Nyll.EtaleHomotopy.Fibration.FrameBaseChange

/-!
# Pullback of normalized frames

Base change of a pointed principal fibration carries a normalized
frame on the source hypercover. The edge cocycle pulls back strictly
because the resulting frame respects the chosen lift.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PointedFibration.Frame

variable {G : Type u} [Group G] {X Y : SimplicialObject Scheme.{u}} {T : Scheme.{u}}
  {x : T ⟶ X _⦋0⦌} {y : T ⟶ Y _⦋0⦌} {P : PointedFibration G y}
  {U : SimplicialHypercover X} {V : SimplicialHypercover Y}
  {u : T ⟶ U.diagonal _⦋0⦌} {v : T ⟶ V.diagonal _⦋0⦌} {f : X ⟶ Y}
  (C : P.Frame V v) (h : x ≫ f.app (op ⦋0⦌) = y) (φ : U.Hom V f)
  (hu : u ≫ φ.diagonal.app (op ⦋0⦌) = v) (hu₀ : u ≫ U.augmentation.app (op ⦋0⦌) = x)

/-- The base change of a frame preserving the marked point. -/
def pullback : (P.pullback f h).Frame U u where
  toFrame := P.baseFrame C.toFrame φ
  point := by
    apply P.baseLevel_ext f (n := op ⦋0⦌)
    · change (u ≫ (P.baseFrame C.toFrame φ).s) ≫ (P.baseChange f).descent.p =
        (P.pullback f h).point ≫ (P.pullback f h).p.app (op ⦋0⦌)
      rw [Category.assoc, PrincipalDescent.Frame.over, hu₀, over_point]
    · change (u ≫ (P.baseFrame C.toFrame φ).s) ≫ P.project f (op ⦋0⦌) =
        (P.pullback f h).point ≫ (P.cartesianProjection f h).map.app (op ⦋0⦌)
      erw [Category.assoc, PrincipalFibration.baseFrame_project, ← Category.assoc,
        hu, C.point, Cartesian.point]

theorem cocycle_pullback :
    (C.pullback h φ hu hu₀).cocycle = C.cocycle.pullback (components.map φ.diagonal) :=
  P.baseFrame_cocycle C.toFrame φ

end EtaleHomotopy.PointedFibration.Frame
