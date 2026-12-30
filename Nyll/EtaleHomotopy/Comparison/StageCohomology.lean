/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.StageFrame
public import Nyll.EtaleHomotopy.Comparison.LocalNaturality

/-!
# Cohomology of a local system given by a presentation

The comparison of cohomology diagrams identifies the colimits over any
two presentations of a given sheaf. To change coefficients, take a common
refinement and use the actual maps of coefficient systems there. The
result is independent of the common refinement.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace EtaleHomotopy.StageFrame

open Comparison EtaleFrame

variable {P : PointFamily.{u}} {X : P.Base} {F G : AbelianSheaf X.obj}
  (e : StageFrame X F) (d : StageFrame X G) (n : ℕ)

/-- The continuous cohomology group of the local system of a presentation.
The coefficient group already belongs to the site universe. -/
abbrev localGroup : Ab.{u + 1} :=
  colimit ((localCoefficientDiagram X (𝟭 Ab.{u + 1}) e.stage n).obj e.system)

/-- Identify the colimit of local cohomology with that of sections. -/
def toSections : e.localGroup n ≅ (HRR.hypercoverCohomology X n).obj F := by
  have : (𝟭 Ab.{u + 1}).PreservesHomology := Functor.preservesHomologyOfExact _
  exact colim.mapIso (localCohomologyDiagramIso X (𝟭 Ab.{u + 1}) e.frame n) ≪≫
    Functor.Final.colimitIso (Over.forget e.stage).op (sectionDiagram X F n)

/-- The comparison with étale cohomology at this presentation. -/
def comparison : e.localGroup n ≅ (cohomology X.obj n).obj F :=
  e.toSections n ≪≫ (HRR.hypercoverCohomologyIso X n).app F

variable {U : HRR P X.obj} (i : U ⟶ e.stage) (j : U ⟶ d.stage)

/-- Comparison with a finer presentation through the colimits of sections. -/
def refineIso : (e.refine i).localGroup n ≅ e.localGroup n :=
  (e.refine i).toSections n ≪≫ (e.toSections n).symm

@[reassoc]
theorem refineIso_comparison :
    (e.refineIso n i).hom ≫ (e.comparison n).hom = ((e.refine i).comparison n).hom := by
  change (((e.refine i).toSections n).hom ≫ (e.toSections n).inv) ≫
      (e.toSections n).hom ≫ _ = _
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  rfl

/-- Change the coefficients by applying a map of local systems at a common stage. -/
def changeAt (f : F ⟶ G) :
    (e.refine i).localGroup n ⟶ (d.refine j).localGroup n :=
  colim.map ((localCoefficientDiagram X (𝟭 Ab.{u + 1}) U n).map
    (frameSystemMap (HRR.ordinary X U) (𝟭 Ab.{u + 1})
      (e.refine i).frame (d.refine j).frame f.hom))

theorem changeAt_comparison (f : F ⟶ G) :
    e.changeAt d n i j f ≫ ((d.refine j).comparison n).hom =
      ((e.refine i).comparison n).hom ≫ (cohomology X.obj n).map f := by
  have : (𝟭 Ab.{u + 1}).PreservesHomology := Functor.preservesHomologyOfExact _
  exact localCohomologyComparison_naturality X (𝟭 Ab.{u + 1})
    (e.refine i).frame (d.refine j).frame f n

/-- Change of local coefficients using a specified common refinement. -/
def changeOver (f : F ⟶ G) : e.localGroup n ⟶ d.localGroup n :=
  (e.refineIso n i).inv ≫ e.changeAt d n i j f ≫ (d.refineIso n j).hom

@[reassoc]
theorem changeOver_comparison (f : F ⟶ G) :
    e.changeOver d n i j f ≫ (d.comparison n).hom =
      (e.comparison n).hom ≫ (cohomology X.obj n).map f := by
  unfold changeOver
  rw [Category.assoc, Category.assoc, refineIso_comparison, changeAt_comparison,
    ← refineIso_comparison, Category.assoc, Iso.inv_hom_id_assoc]

theorem changeOver_eq {V : HRR P X.obj} (a : V ⟶ e.stage) (b : V ⟶ d.stage)
    (f : F ⟶ G) : e.changeOver d n i j f = e.changeOver d n a b f := by
  apply (cancel_mono (d.comparison n).hom).mp
  rw [changeOver_comparison, changeOver_comparison]

end EtaleHomotopy.StageFrame
