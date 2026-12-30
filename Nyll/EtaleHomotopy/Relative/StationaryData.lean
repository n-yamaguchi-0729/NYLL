/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.ConstantPaths
public import Nyll.EtaleHomotopy.Relative.PathSquare

/-!
# Path data for an equalizer over a fixed target

Given parallel arrows into a hypercover over another one, prescribe
their two endpoints and a constant path on their common image. The
relative path lifting result of Lemma 1.3 makes the map to these data
special.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy.SpecialHypercover.Stationary

open Hypercover EtaleDiagram

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y}
  {U V : SpecialHypercover x} {W : Hypercover Y} (p : V.cover.Hom W f)

/-- The endpoint and target path data for a path upstairs. -/
abbrev corner : EtaleDiagram X allDegrees :=
  EtaleDiagram.fiberProduct (productMap V.cover W p) W.pathEndpoints

/-- Assign the two endpoints and the projected path. -/
def pathCorner : V.cover.path.Hom (corner p) (𝟙 X) :=
  fiberLift (productMap V.cover W p) W.pathEndpoints V.cover.pathEndpoints p.pathMap
    (fun n _ => pathEndpoints_productMap V.cover W p n)

theorem pathCorner_special (hp : p.IsSpecial) : (pathCorner p).IsSpecial :=
  isSpecial_pathCorner V.cover W p hp

variable (a b : U ⟶ V)

/-- The constant path on the projected first endpoint. -/
def projected : U.cover.toEtaleDiagram.Hom W.path f :=
  ((a.map.down.comp V.cover.constantPaths).comp p.pathMap).changeBase
    (by rw [Category.id_comp, Category.id_comp])

/-- Evaluating the projected path recovers the common image. -/
@[reassoc]
theorem projected_eval (n : ℕ) (d : ⦋n⦌ ⟶ ⦋1⦌) :
    (projected p a).app n trivial ≫ W.pathEval n d =
      a.map.down.app n trivial ≫ p.app n trivial := by
  change ((a.map.down.app n trivial ≫ V.cover.constantPaths.app n trivial) ≫
    p.pathMap.app n trivial) ≫ W.pathEval n d = _
  rw [Category.assoc, EtaleDiagram.Hom.pathMap_eval, Category.assoc,
    EtaleDiagram.constantPaths_eval_assoc]

variable (h : ∀ n, a.map.down.app n trivial ≫ p.app n trivial =
  b.map.down.app n trivial ≫ p.app n trivial)

include h in
/-- The two endpoints project to the endpoints of the prescribed path. -/
theorem projected_condition (n : ℕ) :
    (pair V.cover V.cover a.map.down b.map.down).app n trivial ≫
        (productMap V.cover W p).app n trivial =
      (projected p a).app n trivial ≫ W.pathEndpoints.app n trivial := by
  apply W.product_ext W
  · have e := productMap_projection V.cover W p 0 n
    change (productMap V.cover W p).app n trivial ≫ (Hypercover.fst W W).app n trivial =
      (Hypercover.fst V.cover V.cover).app n trivial ≫ p.app n trivial at e
    rw [Category.assoc, Category.assoc, e, pair_fst_assoc, pathEndpoints, pair_fst]
    exact (projected_eval p a n (SimplexCategory.const _ _ 0)).symm
  · have e := productMap_projection V.cover W p 1 n
    change (productMap V.cover W p).app n trivial ≫ (Hypercover.snd W W).app n trivial =
      (Hypercover.snd V.cover V.cover).app n trivial ≫ p.app n trivial at e
    rw [Category.assoc, Category.assoc, e, pair_snd_assoc, pathEndpoints, pair_snd, ← h]
    exact (projected_eval p a n (SimplexCategory.const _ _ 1)).symm

/-- Prescribe both faces and the stationary projected path. -/
def data : U.cover.toEtaleDiagram.Hom (corner p) (𝟙 X) :=
  fiberLift (productMap V.cover W p) W.pathEndpoints (pair V.cover V.cover a.map.down b.map.down)
    (projected p a) (fun n _ => projected_condition p a b h n)

/-- The marked constant path supplies the requested data at the marked vertex. -/
theorem data_lift :
    U.lift ≫ (data p a b h).app 0 trivial = V.constantPath ≫ (pathCorner p).app 0 trivial := by
  apply fiber_ext (productMap V.cover W p) W.pathEndpoints
  · rw [Category.assoc, Category.assoc, data, pathCorner, fiberLift_fst, fiberLift_fst]
    exact constantPath_pair a b
  · rw [Category.assoc, Category.assoc, data, pathCorner, fiberLift_snd, fiberLift_snd]
    change U.lift ≫ (a.map.down.app 0 trivial ≫ V.cover.constantPaths.app 0 trivial) ≫
      p.pathMap.app 0 trivial = _
    rw [← Category.assoc, ← Category.assoc, a.w, V.constantPaths_lift]

end EtaleHomotopy.SpecialHypercover.Stationary
