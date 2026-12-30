/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.TopologicalType.Augmentation
public import Nyll.EtaleHomotopy.Components.Hypercover

/-!
# Connected components of the étale topological type

Friedlander, *Étale Homotopy of Simplicial Schemes*, Proposition 5.2.
The comparison is already an isomorphism on every hypercover, and the
resulting pro-isomorphism is natural in the simplicial scheme.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {P : PointFamily.{u}}

instance etaleTypeComparison_isIso_π₀ (X : P.Base) :
    IsIso ((etaleTypeComparison P SSet.π₀Functor).app X) := by
  apply isIso_etaleTypeComparison
  intro U
  have := LocallyNoetherianLevels.level (X := X.obj) (op ⦋0⦌)
  exact (HRR.ordinary X U).isIso_mapπ₀_augmentation

/-- The pro-set of connected components of the étale type is the constant pro-set on
the connected components of the simplicial scheme. -/
def etaleTypeπ₀Iso (X : P.Base) :
    ProSSet.π₀.obj (etaleType X) ≅ (Pro.const (Type u)).obj (components.obj X.obj).π₀ :=
  @asIso _ _ _ _ ((etaleTypeComparison P SSet.π₀Functor).app X)
    (etaleTypeComparison_isIso_π₀ X)

/-- The isomorphism of connected components is natural in the base. -/
def etaleTypeπ₀NatIso (P : PointFamily.{u}) :
    etaleTopologicalType P ⋙ ProSSet.π₀ ≅
      P.forgetBase ⋙ components ⋙ SSet.π₀Functor ⋙ Pro.const (Type u) :=
  NatIso.ofComponents etaleTypeπ₀Iso (fun f => (etaleTypeComparison P SSet.π₀Functor).naturality f)

/-- At every stage the isomorphism is represented by the augmentation of the diagonal. -/
theorem etaleTypeπ₀Iso_stage (X : P.Base) (U : HRR P X.obj) :
    Pro.toConstEquiv _ _ (etaleTypeπ₀Iso X).hom =
      (ProSSet.π₀.obj (etaleType X)).stage U
        (SSet.π₀Functor.map (components.map (HRR.ordinary X U).augmentation)) :=
  Pro.toConstEquiv_coconeMap (X := ProSSet.π₀.obj (etaleType X))
    (comparisonLegs SSet.π₀Functor X) U

end EtaleHomotopy
