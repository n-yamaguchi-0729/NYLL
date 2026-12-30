/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.HomotopyPro
public import Nyll.EtaleHomotopy.Pro.Slices.Reindex
public import Nyll.EtaleHomotopy.Pro.Completion.SharpFundamentalGroup

/-!
# The cohomological condition of the pro-Whitehead theorem

Friedlander, Theorem 6.2(c). The condition is stated for actual
pullbacks on all local systems and every representative of a component.
A change of index can be tested by the canonical maps on the slice
colimits with the identity representative at each target stage.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite

universe w t u

namespace EtaleHomotopy.ProHoPointedSSet

open LocalSystem.Homotopy

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}}

/-- The fundamental pro-group and continuous cohomology with all small
abelian local systems detect the condition in Theorem 6.2(c). -/
structure CohomologicalEquivalence (f : P ⟶ Q) : Prop where
  /-- The fundamental pro-group comparison. -/
  fundamental : IsIso (homotopyProπ₁.map ((Pro.map connectedInclusion).map f))
  /-- Invertibility on any local coefficient system, on every representative. -/
  localIso {j : Q.I} {M : AddCommGrpCat.{u}} {q : ℕ} (a : Model M q (Q.diagram.obj j).obj)
    {i : P.I} {l : P.diagram.obj i ⟶ Q.diagram.obj j} (hl : P.stage i l = f.app j) :
    IsIso (localCohomologyMap f a hl)

/-- Weak equivalence implies the cohomological condition. -/
theorem cohomologicalEquivalence_of_weakEquivalence (f : P ⟶ Q)
    (hf : proWeakEquivalences ((Pro.map connectedInclusion).map f)) :
    CohomologicalEquivalence f where
  fundamental := isIso_π₁_of_weakEquivalence _ hf
  localIso := by
    intro j M q a i l hl
    exact isIso_localCohomologyMap_of_weakEquivalence f a hl hf

variable {j : Q.I} {M : AddCommGrpCat.{u}} {q : ℕ}

/-- It suffices to use a single representative for a component. -/
theorem isIso_localCohomologyMap_of_rep (f : P ⟶ Q) (a : Model M q (Q.diagram.obj j).obj)
    {i k : P.I} {l : P.diagram.obj i ⟶ Q.diagram.obj j} (hl : P.stage i l = f.app j)
    {r : P.diagram.obj k ⟶ Q.diagram.obj j} (hr : P.stage k r = f.app j)
    (h : IsIso (localCohomologyMap f a hl)) : IsIso (localCohomologyMap f a hr) :=
  Pro.Slice.isIso_pullback_of_rep (overCohomology a ⋙ AddCommGrpCat.uliftFunctor.{max w t})
    f (c := 𝟙 _) (b := l) (d := r) ((P.post_id (f.app j)).trans hl.symm)
    ((P.post_id (f.app j)).trans hr.symm) h

/-- Cohomology on refinements of the stage at which the system is specified. -/
abbrev localDiagram (P : Pro.{w, t} ConnectedHoPointedSSet.{u}) (i : P.I)
    (a : Model M q (P.diagram.obj i).obj) : (Over i)ᵒᵖ ⥤ AddCommGrpCat.{max w t u} :=
  Pro.Slice.Fiber.diagram P (i := i) (𝟙 _) (overCohomology a)

variable (P) {J : Type w} [Category.{t} J] [IsCofiltered J] (H : J ⥤ P.I)

/-- For a reindexing it suffices to test the fundamental group and the
colimit comparisons on the refinements of one stage at a time. -/
theorem cohomologicalEquivalence_reindex
    (hπ : IsIso (homotopyProπ₁.map ((Pro.map connectedInclusion).map (P.reindexHom H))))
    (h : ∀ (j : J) {M : AddCommGrpCat.{u}} {q : ℕ} (a : Model M q (P.diagram.obj (H.obj j)).obj),
      IsIso (colimit.pre (localDiagram P (H.obj j) a) (Over.post (X := j) H).op)) :
    CohomologicalEquivalence (P.reindexHom H) where
  fundamental := hπ
  localIso {j M q} a {i l} hl := by
    refine isIso_localCohomologyMap_of_rep (P.reindexHom H) a
      (i := H.obj j) (l := 𝟙 _) rfl hl ?_
    let F := overCohomology a ⋙ AddCommGrpCat.uliftFunctor.{max w t}
    change IsIso (Pro.Slice.pullback F (P.reindexHom H) (Pro.Slice.reindex_over P H j (𝟙 _)))
    erw [Pro.Slice.pullback_reindex F P H j (𝟙 _)]
    exact h j a

end EtaleHomotopy.ProHoPointedSSet
