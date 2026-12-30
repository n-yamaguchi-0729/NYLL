/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.Localization
public import Nyll.EtaleHomotopy.Pro.Completion.SharpInvariant
public import Nyll.EtaleHomotopy.Pro.Extension.Pullback
public import Nyll.EtaleHomotopy.Pro.NaturalTransformation

/-!
# Marked local cohomology of a pro-homotopy type

In degree `q` the functor of marked classes factors through the derived
coskeleton tower from stage `max 1 q` onwards. A pro-weak equivalence
therefore induces a bijection on the filtered colimit of marked classes.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe w t u

namespace EtaleHomotopy

open LocalSystem

variable (M : AddCommGrpCat.{u}) (q : ℕ)

namespace Coskeleton

/-- The unit of singular realization preserves the entire set of marked classes. -/
theorem isIso_marked_singularUnit (X : PointedSSet.{u}) :
    IsIso ((markedCohomologyFunctor M q).rightOp.map (singularUnit.app X)) := by
  have := isEquivalence_realizationUnit X.right
  have : (pullbackFunctor AddCommGrpCat.{u} (singularUnit.app X).right).IsEquivalence :=
    isEquivalence_pullbackFunctor AddCommGrpCat.{u} (sSetTopAdj.unit.app X.right)
  exact (isIso_op_iff _).mpr ((CategoryTheory.isIso_iff_bijective _).mpr
    (bijective_markedCohomology_pull (singularUnit.app X) (q := q)
      (isIso_pullCohomology_realizationUnit q X.right) M))

/-- Marked cohomology stabilizes in the positive derived tower. -/
theorem isIso_toDerived_marked (X : PointedSSet.{u}) (k : ℕᵒᵖ) (h : max 1 q ≤ k.unop) :
    IsIso ((homotopyMarked M q).map (pointedHomotopyType.map (toDerived X k))) := by
  apply (NatIso.isIso_map_iff (homotopyMarkedIso M q) _).mpr
  erw [toDerived_eq, CategoryTheory.Functor.map_comp]
  exact IsIso.comp_isIso' (isIso_marked_singularUnit M q X)
    (isIso_markedCohomology_unit M q _ (Nat.succ_le_succ (le_of_max_le_left h))
      (Nat.lt_succ_of_le (le_of_max_le_right h)))

/-- Weak equivalences give isomorphic inverse systems of marked classes in the opposite category. -/
theorem isIso_proMarked {X Y : Pro.{w, t} HoPointedSSet.{u}} (f : X ⟶ Y)
    (hf : proWeakEquivalences f) :
    IsIso ((Pro.map (homotopyMarked M q)).map f) :=
  isIso_map_of_weakEquivalence _ (max 1 q) (isIso_toDerived_marked M q) f hf

end Coskeleton

namespace ProSSet

/-- Marked cohomology classes, with the local system allowed to vary over all stages. -/
def markedCohomology :
    (Pro.{w, t} PointedSSet.{u})ᵒᵖ ⥤ Type (max w (u + 1)) :=
  Pro.extend (markedCohomologyFunctor M q ⋙ uliftFunctor.{w})

/-- The marked classes are invariant under pro-weak equivalences. -/
theorem isIso_markedCohomology_of_weakEquivalence {X Y : Pro.{w, t} PointedSSet.{u}}
    (f : X ⟶ Y) (hf : proWeakEquivalences ((Pro.map pointedHomotopyType).map f)) :
    IsIso ((markedCohomology M q).map f.op) := by
  let e := eqToIso (Pro.map_comp.{w, t} pointedHomotopyType (homotopyMarked M q)).symm ≪≫
    Pro.mapNatIso (homotopyMarkedIso M q)
  have h : IsIso ((Pro.map (markedCohomologyFunctor M q).rightOp).map f) :=
    (NatIso.isIso_map_iff e f).mp (Coskeleton.isIso_proMarked M q _ hf)
  let F := unopUnop (Type (u + 1)) ⋙ uliftFunctor.{w}
  change IsIso (Pro.extendMap ((markedCohomologyFunctor M q).rightOp.op ⋙ F) f)
  rw [← Pro.extendMap_map]
  exact ((Pro.extend F).mapIso
    (asIso ((Pro.map (markedCohomologyFunctor M q).rightOp).map f)).op).isIso_hom

end ProSSet

end EtaleHomotopy
