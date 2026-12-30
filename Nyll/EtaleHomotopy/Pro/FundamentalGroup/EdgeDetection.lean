/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.EdgeProClassification
public import Nyll.EtaleHomotopy.Pro.Detection

/-!
# Detecting isomorphisms on fundamental pro-groups

A map of stagewise connected pointed systems induces an isomorphism of
fundamental pro-groups exactly when it induces a bijection on pointed
gauge classes for every group. This is the algebraic detection step of
Friedlander, Corollary 5.7.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe w t u

namespace EtaleHomotopy.ProSSet

variable {P Q : Pro.{w, t} (Under (SSet.stdSimplex.{u}.obj ⦋0⦌))}
  [∀ i : P.I, (P.diagram.obj i).right.IsPreconnected]
  [∀ j : Q.I, (Q.diagram.obj j).right.IsPreconnected]

/-- Detect isomorphisms on fundamental pro-groups by pointed edge cocycles. -/
theorem isIso_π₁_map_iff_bijective_edgeClasses (f : P ⟶ Q) :
    IsIso (π₁.map f) ↔ ∀ (G : Type u) [Group G], Function.Bijective ((edgeClasses G).map f.op) := by
  rw [Pro.isIso_iff_bijective_toConst]
  constructor
  · intro h G _
    refine ((edgeClassesEquiv P G).bijective.of_comp_iff' _).mp ?_
    exact (show (edgeClassesEquiv P G) ∘ ((edgeClasses G).map f.op) =
      (fun g ↦ π₁.map f ≫ g) ∘ (edgeClassesEquiv Q G) from
        funext (edgeClassesEquiv_pullback P f)).symm ▸
      (h (GrpCat.of G)).comp (edgeClassesEquiv Q G).bijective
  · intro h G
    refine (Function.Bijective.of_comp_iff _ (edgeClassesEquiv Q G).bijective).mp ?_
    exact (show (edgeClassesEquiv P G) ∘ ((edgeClasses G).map f.op) =
      (fun g ↦ π₁.map f ≫ g) ∘ (edgeClassesEquiv Q G) from
        funext (edgeClassesEquiv_pullback P f)) ▸
      (edgeClassesEquiv P G).bijective.comp (h G)

end EtaleHomotopy.ProSSet
