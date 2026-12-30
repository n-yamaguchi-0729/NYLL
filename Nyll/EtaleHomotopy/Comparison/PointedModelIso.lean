/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.PointedModelDiagram
public import Nyll.EtaleHomotopy.Comparison.SliceReindex

/-!
# The diagram isomorphism for pointed local coefficients

The groups on the pointed hypercover diagram constructed using a sheaf
model are naturally isomorphic to the coefficient groups on the
localized diagram. Thus both constructions give the same test on a
reindexed family.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PointedHR

open Comparison LocalSystem LocalSystem.Homotopy

variable {X : SimplicialObject Scheme.{u}} {P : PointFamily.{u}} {i : P.ι}
  [LocallyNoetherianLevels X] [(components.obj X).IsPreconnected]
  {x : P.spec i ⟶ X _⦋0⦌} {U : PointedHypercover x} {M : Ab.{u}} {q : ℕ}
  (a : BasedClass M q (U.stage (P.pt i))) (D : AbelianSystemModel U.cover a.system)

/-- Simultaneous comparison of all refinements with the diagram in the homotopy category. -/
def markedDiagramIso : localDiagram (U := U) D q ≅ markedDiagram a :=
  NatIso.ofComponents (fun R ↦ liftAb.mapIso (refinedModelIso a R.unop)) (by
    intro R S f
    refine ConcreteCategory.hom_ext _ _ fun v ↦ localizedClass_injective a S.unop ?_
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    refine (localizedClass_change a S.unop _).trans ?_
    refine (geometricClass_map a f.unop D v).symm.trans ?_
    rw [← localizedClass_change a R.unop v]
    exact localizedClass_map a f.unop _)

variable {J : Type (u + 1)} [Category.{u + 1} J] (H : J ⥤ PointedHR x)

/-- Transfer a colimit comparison on the geometric diagram to the localized diagram. -/
theorem isIso_pre_markedDiagram (j : J) (a : BasedClass M q ((H.obj j).as.stage (P.pt i)))
    (D : AbelianSystemModel (H.obj j).as.cover a.system)
    (h : IsIso (colimit.pre (localDiagram (U := (H.obj j).as) D q)
      (Over.post (X := j) H).op)) :
    IsIso (colimit.pre (markedDiagram a) (Over.post (X := j) H).op) :=
  isIso_pre_of_iso (Over.post (X := j) H).op (markedDiagramIso a D).symm h

end EtaleHomotopy.PointedHR
