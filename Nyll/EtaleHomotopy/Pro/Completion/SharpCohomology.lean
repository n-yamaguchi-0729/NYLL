/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.RealizationIso
public import Nyll.EtaleHomotopy.Pro.Completion.Cohomology
public import Nyll.EtaleHomotopy.Pro.Completion.Forget
public import Nyll.EtaleHomotopy.Pro.Completion.SharpInvariant

/-!
# Constant cohomology is invariant under pro-weak equivalences

Friedlander, Theorem 6.2, implication from (a) to the cohomology
statement in (c) with arbitrary constant abelian coefficients. In fact
the inverse systems of cohomology groups in the opposite category are
already isomorphic before passing to the continuous cohomology groups.
No connectedness or size restriction on the index is needed.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe w t u

namespace EtaleHomotopy

namespace Coskeleton

variable (M : AddCommGrpCat.{u}) (q : ℕ)

/-- The concrete map to a stage of the derived tower induces a cohomology
isomorphism in the stable range. -/
theorem isIso_toDerived_cohomology (X : PointedSSet.{u}) (k : ℕᵒᵖ) (h : q ≤ k.unop) :
    IsIso ((simplicialCohomology M q).map (toDerived X k).right.op) := by
  change IsIso ((simplicialCohomology M q).map
    (sSetTopAdj.unit.app X.right ≫ (unit (k.unop + 1)).app _).op)
  rw [op_comp, CategoryTheory.Functor.map_comp]
  exact IsIso.comp_isIso' (isIso_unit_cohomology M _ (Nat.lt_succ_of_le h))
    (inferInstanceAs (IsIso ((realizationCohomologyComparison M q).app (op X.right))))

/-- Constant cohomology as a covariant functor to the opposite category. -/
abbrev cohomologyInvariant : HoPointedSSet.{u} ⥤ AddCommGrpCat.{u}ᵒᵖ :=
  forgetHoPointedSSet ⋙ (homotopyCohomology M q).rightOp

/-- The invariant stabilizes after degree `q` in the positive tower. -/
theorem isIso_cohomologyInvariant (X : PointedSSet.{u}) (k : ℕᵒᵖ) (h : q ≤ k.unop) :
    IsIso ((cohomologyInvariant M q).map (pointedHomotopyType.map (toDerived X k))) := by
  apply (NatIso.isIso_map_iff
    (Functor.isoWhiskerRight forgetHoPointedSSetIso (homotopyCohomology M q).rightOp)
    (toDerived X k)).mpr
  apply (isIso_op_iff _).mpr
  exact (NatIso.isIso_map_iff (simplicialCohomologyIso M q)
    (toDerived X k).right.op).mpr (isIso_toDerived_cohomology M q X k h)

/-- A pro-weak equivalence induces an isomorphism of the systems in the
opposite category, prior to the colimit. -/
theorem isIso_proCohomology {X Y : Pro.{w, t} HoPointedSSet.{u}} (f : X ⟶ Y)
    (hf : proWeakEquivalences f) :
    IsIso ((Pro.map (cohomologyInvariant M q)).map f) :=
  isIso_map_of_weakEquivalence _ q (isIso_cohomologyInvariant M q) f hf

end Coskeleton

open Coskeleton

/-- The constant-coefficient cohomology assertion of Theorem 6.2 (a) ⇒ (c). -/
theorem isIso_cohomology_of_proWeakEquivalence (M : AddCommGrpCat.{u}) (q : ℕ)
    {X Y : Pro.{w, t} HoPointedSSet.{u}} (f : X ⟶ Y) (hf : proWeakEquivalences f) :
    IsIso ((ProHoSSet.cohomology M q).map ((Pro.map forgetHoPointedSSet).map f).op) := by
  let H := homotopyCohomology M q ⋙ AddCommGrpCat.uliftFunctor.{max w t}
  let F := unopUnop AddCommGrpCat.{u} ⋙ AddCommGrpCat.uliftFunctor.{max w t}
  change IsIso (Pro.extendMap H ((Pro.map forgetHoPointedSSet).map f))
  rw [Pro.extendMap_map]
  change IsIso (Pro.extendMap ((cohomologyInvariant M q).op ⋙ F) f)
  rw [← Pro.extendMap_map]
  have := isIso_proCohomology M q f hf
  exact ((Pro.extend F).mapIso
    (asIso ((Pro.map (cohomologyInvariant M q)).map f)).op).isIso_hom

end EtaleHomotopy
