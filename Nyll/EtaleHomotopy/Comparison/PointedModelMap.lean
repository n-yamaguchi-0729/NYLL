/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.PointedConnectedType
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.Triangle

/-!
# Marked classes in the pointed hypercover cohomology diagram

Pulling back along a representative of a refinement and changing the
chosen model of the resulting system acts exactly as pullback of the
marked class in the localized category.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace LocalSystem

variable {K Y : SSet.{u}} {L : LocalSystem Y Ab.{u}} {f g : K ⟶ Y}
  {x x' : K _⦋0⦌} {y y' : Y _⦋0⦌}

/-- Rewriting the two base vertices does not change the marked condition. -/
theorem IsMarkedIso.of_vertex_eq {hf : f.app _ x = y} {hg : g.app _ x = y}
    {e : L.pullback f ≅ L.pullback g} (h : IsMarkedIso hf hg e)
    (hx : x = x') (hy : y = y') (hf' : f.app _ x' = y') (hg' : g.app _ x' = y') :
    IsMarkedIso hf' hg' e := by
  subst x' y'
  exact h

end LocalSystem

namespace PointedHypercover

open Comparison LocalSystem

variable {X : SimplicialObject Scheme.{u}} {P : PointFamily.{u}} {i : P.ι}
  {x : P.spec i ⟶ X _⦋0⦌} {U V W : PointedHypercover x}
  {M : Ab.{u}} {q : ℕ} (a : BasedClass M q (U.stage (P.pt i)))

/-- The marked identification at a refinement induces equality of marked classes. -/
theorem valueClass_change (c d : W ⟶ U)
    (e : a.system.pullback (components.map c.val.down.diagonal) ≅
      a.system.pullback (components.map d.val.down.diagonal))
    (he : IsMarkedIso (map_vertex c) (map_vertex d) e)
    (v : (a.pull (stageMap (P.pt i) c)).group) :
    (a.pull (stageMap (P.pt i) c)).valueClass v =
      (a.pull (stageMap (P.pt i) d)).valueClass
        ((cohomologyFunctor _ q).map e.hom v) := by
  apply BasedClass.toClass_eq_iff.mpr
  have h := he.of_vertex_eq (W.baseVertex_stage (P.pt i)).symm
    (U.baseVertex_stage (P.pt i)).symm (map_baseVertex (stageMap (P.pt i) c))
    (map_baseVertex (stageMap (P.pt i) d))
  exact ⟨e, (Category.assoc _ _ a.mark.hom).symm.trans
    (congrArg (· ≫ a.mark.hom) h), rfl⟩

/-- Pullback in the local cohomology diagram agrees with the pullback of classes. -/
theorem valueClass_refine (c : V ⟶ U) (g : W ⟶ V)
    (v : liftAb.obj (a.pull (stageMap (P.pt i) c)).group) :
    MarkedCohomology.pull (stageMap (P.pt i) g)
        ((a.pull (stageMap (P.pt i) c)).valueClass v.down) =
      (a.pull (stageMap (P.pt i) (g ≫ c))).valueClass
        (((liftedCosimplicialCohomology q).map
          (a.system.pullAlong (components.map g.val.down.diagonal)
            (comp_components c g))) v).down :=
  congrArg BasedClass.toClass (a.overValue_pull.{u + 1} (stageMap (P.pt i) g)
    ((stages x (P.pt i)).map_comp g c).symm v)

end PointedHypercover

end EtaleHomotopy
