/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.Type
public import Nyll.EtaleHomotopy.Finiteness.Vertices
public import Nyll.EtaleHomotopy.Fibration.ProRestriction

/-!
# The fundamental pro-group comparison for Corollary 7.2

Covering the vertices suffices for pointed principal fibrations.
The noetherian system satisfies this condition by initiality of
evaluation at horizontal degree zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy.PointedNHR

variable {P : PointFamily.{u}} {i : P.ι} {X : SimplicialObject Scheme.{u}}
  [(components.obj X).IsPreconnected] (hb : NoetherianLevels X)
  (x : P.spec i ⟶ X _⦋0⦌) (t : P.spec i)

/-- Restriction to pointed noetherian hypercovers induces an isomorphism
on the fundamental pro-group. -/
theorem isIso_π₁_comparison :
    IsIso (homotopyProπ₁.map (comparison hb x t)) := by
  have := hb.locallyNoetherian
  have := isCofiltered hb x
  exact PointedHR.isIso_π₁_reindex t (noetherianPointedHypercover x).ι (coversVertices hb x)

/-- The fundamental group of the noetherian type classifies pointed
principal fibrations for every discrete group. -/
def classification (G : Type u) [Group G] :
    (homotopyProπ₁.obj (proType hb x t) ⟶ (Pro.const _).obj (GrpCat.of G)) ≃
      PointedFibration.Classes G x := by
  have := hb.locallyNoetherian
  have := isCofiltered hb x
  let D := (noetherianPointedHypercover x).ι
  exact (Iso.homCongr (PointedHR.proGroupIso t D) (Iso.refl _)).trans
    (PointedHR.classification t D (coversVertices hb x) G)

end EtaleHomotopy.PointedNHR
