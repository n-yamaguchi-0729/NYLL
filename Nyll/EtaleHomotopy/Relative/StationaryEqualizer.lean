/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.StationaryData

/-!
# Homotopy equalizer over a fixed hypercover

For two special maps whose compositions to the target agree, pull the
relative path object back over their prescribed stationary data. The
resulting refinement equalizes them up to a homotopy that fixes both
the target and the marked point.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy.SpecialHypercover.Stationary

open Hypercover EtaleDiagram

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y}
  {U V : SpecialHypercover x} {W : Hypercover Y} (p : V.cover.Hom W f)
  (hp : p.IsSpecial) (a b : U ⟶ V)
  (h : ∀ n, a.map.down.app n trivial ≫ p.app n trivial =
    b.map.down.app n trivial ≫ p.app n trivial)

/-- The special refinement carrying the homotopy over the target. -/
def equalizer : SpecialHypercover x where
  cover := Hypercover.ofSpecial (V := U.cover)
    (isSpecial_fiberFst (data p a b h) (pathCorner p) (pathCorner_special p hp))
  lift := pullback.lift U.lift V.constantPath (data_lift p a b h)
  over := (pullback.lift_fst_assoc _ _ _ _).trans U.over

/-- Projection of the equalizing refinement. -/
def projection : equalizer p hp a b h ⟶ U :=
  ⟨⟨fiberFst (data p a b h) (pathCorner p)⟩,
    isSpecial_fiberFst _ _ (pathCorner_special p hp), pullback.lift_fst _ _ _⟩

/-- The lifted path. -/
def path : (equalizer p hp a b h).cover.toEtaleDiagram.Hom V.cover.path (𝟙 X) :=
  fiberSnd (data p a b h) (pathCorner p)

theorem path_lift :
    (equalizer p hp a b h).lift ≫ (path p hp a b h).app 0 trivial = V.constantPath :=
  pullback.lift_snd _ _ _

/-- The lifted path realizes the prescribed data. -/
@[reassoc]
theorem path_data (n : ℕ) :
    (projection p hp a b h).map.down.app n trivial ≫ (data p a b h).app n trivial =
      (path p hp a b h).app n trivial ≫ (pathCorner p).app n trivial :=
  (EtaleDiagram.isPullback_fiber (data p a b h) (pathCorner p) n trivial).w

/-- First coordinate of the lifting equation. -/
@[reassoc]
theorem path_endpoints (n : ℕ) :
    (projection p hp a b h).map.down.app n trivial ≫
        (pair V.cover V.cover a.map.down b.map.down).app n trivial =
      (path p hp a b h).app n trivial ≫ V.cover.pathEndpoints.app n trivial := by
  have e := path_data_assoc p hp a b h n
    ((fiberFst (productMap V.cover W p) W.pathEndpoints).app n trivial)
  rw [data, pathCorner, fiberLift_fst, fiberLift_fst] at e
  exact e

/-- Second coordinate of the lifting equation. -/
@[reassoc]
theorem path_target (n : ℕ) :
    (projection p hp a b h).map.down.app n trivial ≫ (projected p a).app n trivial =
      (path p hp a b h).app n trivial ≫ p.pathMap.app n trivial := by
  have e := path_data_assoc p hp a b h n
    ((fiberSnd (productMap V.cover W p) W.pathEndpoints).app n trivial)
  rw [data, pathCorner, fiberLift_snd, fiberLift_snd] at e
  exact e

/-- The homotopy respects the marked vertex. -/
def homotopy : Homotopy (projection p hp a b h ≫ a) (projection p hp a b h ≫ b) where
  hom :=
    { app n d := (path p hp a b h).app n trivial ≫ V.cover.pathEval n d
      w n d := by rw [Category.assoc, pathEval_π, EtaleDiagram.Hom.w]
      naturality c d := by
        rw [EtaleDiagram.Hom.naturality_assoc, path_naturality, Category.assoc]
      zero n := by
        have e := path_endpoints_assoc p hp a b h n ((Hypercover.fst V.cover V.cover).app n trivial)
        rw [pair_fst, pathEndpoints, pair_fst] at e
        exact e.symm
      one n := by
        have e := path_endpoints_assoc p hp a b h n ((Hypercover.snd V.cover V.cover).app n trivial)
        rw [pair_snd, pathEndpoints, pair_snd] at e
        exact e.symm }
  marked := pathEval_marked (V := V) (E := equalizer p hp a b h) (path p hp a b h)
    (path_lift p hp a b h)

/-- Every time slice has the same projection to the target. -/
theorem homotopy_stationary (n : ℕ) (d : ⦋n⦌ ⟶ ⦋1⦌) :
    (homotopy p hp a b h).hom.app n d ≫ p.app n trivial =
      (projection p hp a b h ≫ a).map.down.app n trivial ≫ p.app n trivial := by
  change ((path p hp a b h).app n trivial ≫ V.cover.pathEval n d) ≫ p.app n trivial =
    ((projection p hp a b h).map.down.app n trivial ≫ a.map.down.app n trivial) ≫ p.app n trivial
  rw [Category.assoc, ← p.pathMap_eval, ← Category.assoc, ← path_target,
    Category.assoc, projected_eval, Category.assoc]

end EtaleHomotopy.SpecialHypercover.Stationary
