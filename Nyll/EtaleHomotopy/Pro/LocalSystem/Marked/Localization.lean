/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.Realization
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Cover.Truncation
public import Nyll.EtaleHomotopy.Pro.Completion.TowerFundamentalGroup

/-!
# Marked cohomology in the pointed homotopy category

Both the coefficient system and the class are invariant under weak
equivalences. In degree `q`, marking and cohomology together stabilize
at any coskeleton of degree at least `max 2 (q+1)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe u v s

namespace EtaleHomotopy.LocalSystem

/-- A simplicial weak equivalence induces an equivalence of categories of local systems. -/
theorem isEquivalence_pullback_of_weakEquivalence {X Y : SSet.{u}}
    (A : Type s) [Category.{v} A] (f : X ⟶ Y) (hf : simplicialWeakEquivalences f) :
    (pullbackFunctor A f).IsEquivalence := by
  obtain ⟨e, he⟩ := hf
  let g := TopCat.toSSet.map (SSet.toTop.map f)
  let η := sSetTopAdj.unit
  have hg : (SSet.mapFundamentalGroupoid g).IsEquivalence :=
    singularFundamentalGroupoid_isEquivalence (SSet.toTop.map f) e he
  have hX := isEquivalence_realizationUnit X
  have hY := isEquivalence_realizationUnit Y
  have : (pullbackFunctor A (η.app Y)).IsEquivalence := isEquivalence_pullbackFunctor _ _
  have hh : (pullbackFunctor A (η.app Y) ⋙ pullbackFunctor A f).IsEquivalence := by
    change (pullbackFunctor A (f ≫ η.app Y)).IsEquivalence
    have eq : f ≫ η.app Y = η.app X ≫ g := η.naturality f
    rw [eq]
    have := isEquivalence_pullbackFunctor A g
    have := isEquivalence_pullbackFunctor A (sSetTopAdj.unit.app X)
    exact inferInstanceAs ((pullbackFunctor A g ⋙
      pullbackFunctor A (sSetTopAdj.unit.app X)).IsEquivalence)
  exact Functor.isEquivalence_of_comp_left (pullbackFunctor A (η.app Y)) _

variable (M : AddCommGrpCat.{u}) (q : ℕ)

/-- Marked cohomology inverts all pointed weak equivalences. -/
theorem markedCohomology_inverts :
    pointedWeakEquivalences.{u}.IsInvertedBy (markedCohomologyFunctor M q).rightOp := by
  intro X Y f hf
  have := isEquivalence_pullback_of_weakEquivalence AddCommGrpCat.{u} f.right hf
  exact (isIso_op_iff _).mpr ((CategoryTheory.isIso_iff_bijective _).mpr
    (bijective_markedCohomology_pull f (isIso_pullCohomology_of_weakEquivalence q f.right hf) M))

/-- The localized functor of marked cohomology classes, written covariantly. -/
def homotopyMarked : HoPointedSSet.{u} ⥤ (Type (u + 1))ᵒᵖ :=
  Localization.lift _ (markedCohomology_inverts M q) pointedHomotopyType

/-- Evaluation after localization gives back the original marked classes. -/
def homotopyMarkedIso :
    pointedHomotopyType.{u} ⋙ homotopyMarked M q ≅ (markedCohomologyFunctor M q).rightOp :=
  Localization.fac _ (markedCohomology_inverts M q) pointedHomotopyType

/-- The unit of a sufficiently high coskeleton preserves marked classes. -/
theorem isIso_markedCohomology_unit (X : PointedSSet.{u}) {n : ℕ} (h : 2 ≤ n) (hq : q < n) :
    IsIso ((markedCohomologyFunctor M q).rightOp.map ((Coskeleton.pointedUnit n).app X)) := by
  let f := (Coskeleton.pointedUnit n).app X
  have : (SSet.mapFundamentalGroupoid f.right).IsEquivalence :=
    SSet.isEquivalence_mapFundamentalGroupoid _ (Coskeleton.unit_truncation X.right h)
  have := isEquivalence_pullbackFunctor AddCommGrpCat.{u} f.right
  exact (isIso_op_iff _).mpr ((CategoryTheory.isIso_iff_bijective _).mpr
    (bijective_markedCohomology_pull f (q := q) (fun L ↦ isIso_pullCochains_unit X.right hq L) M))

end EtaleHomotopy.LocalSystem
