/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Category
public import Nyll.EtaleHomotopy.Pro.StageColimit
public import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# The limit-colimit formula for pro-morphisms

Here both limits and colimits are the categorical constructions in
types. Compare Friedlander, *Étale Homotopy of Simplicial Schemes*,
pp. 35–36.
-/

@[expose] public section

open CategoryTheory Limits

universe w t v u

namespace EtaleHomotopy.Pro

variable {C : Type u} [Category.{v} C]

variable (X Y : Pro.{w, t} C)

/-- The set of maps into an inverse system is the limit of the sets of
maps into its stages. -/
noncomputable def homEquivLimit : (X ⟶ Y) ≃ limit (Y.diagram ⋙ X.toFunctor) :=
  (homEquivSections X Y).trans (Types.limitEquivSections _).symm

/-- The projections of the limit give the components of the morphism. -/
@[simp]
theorem homEquivLimit_π (f : X ⟶ Y) (j : Y.I) :
    limit.π (Y.diagram ⋙ X.toFunctor) j (homEquivLimit X Y f) = f.app j :=
  Types.limitEquivSections_symm_apply _ _ _

/-- The hom set of the pro-category is a limit over the target of
filtered colimits of lifted hom sets over the source. -/
noncomputable def homEquivLimitColimit :
    (X ⟶ Y) ≃ limit (Y.diagram ⋙ X.stageFamily ⋙ colim) :=
  (homEquivLimit X Y).trans
    (lim.mapIso (Functor.isoWhiskerLeft Y.diagram X.stageColimitIso.symm)).toEquiv

end EtaleHomotopy.Pro
