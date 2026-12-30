/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.MarkedModel
public import Nyll.EtaleHomotopy.Fibration.PointedCohomology

/-!
# Local coefficients on the pointed hypercover diagram

Fix a system at a pointed hypercover. Over this stage every object has
a representative map of pointed hypercovers. Pull back the system along
that map. A transition first pulls back along an actual representative
and then identifies the resulting coefficients at the base vertex.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PointedHR

open Comparison PointedHypercover

variable {X : SimplicialObject Scheme.{u}} {P : PointFamily.{u}} {i : P.ι}
  {x : P.spec i ⟶ X _⦋0⦌} {U : PointedHypercover x}

/-- Index the local coefficient diagram by the slice over the chosen stage. -/
abbrev slice (U : PointedHypercover x) := Over ((quotient x).obj U)

/-- A representative of the structure map of a pointed refinement. -/
def chosenRefinement (R : slice U) : R.left.as ⟶ U :=
  (exists_map R.hom).choose

/-- The section diagram restricted to the slice at the stage of definition. -/
abbrev sectionDiagram (U : PointedHypercover x) (F : AbelianSheaf X) (n : ℕ) :
    (slice U)ᵒᵖ ⥤ Ab.{u + 1} :=
  (Over.forget ((quotient x).obj U)).op ⋙ (forget x).op ⋙
    SimplicialHR.sectionCohomology F.obj n

theorem sectionDiagram_map (F : AbelianSheaf X) (n : ℕ) {R S : slice U} (f : R ⟶ S)
    (g : R.left.as ⟶ S.left.as) (hg : (quotient x).map g = f.left) :
    (sectionDiagram U F n).map f.op =
      HomologicalComplex.homologyMap
        ((SimplicialHypercover.sectionCochains F.obj).map g.val.op) n := by
  change (SimplicialHR.sectionCohomology F.obj n).map ((forget x).map f.left).op = _
  rw [← hg]
  rfl

variable [LocallyNoetherianLevels X] {L : LocalSystem (components.obj U.cover.diagonal) Ab.{u}}
  (M : AbelianSystemModel U.cover L) (n : ℕ)

/-- Cohomology computed at a representative of the structure map. -/
abbrev localGroup (L : LocalSystem (components.obj U.cover.diagonal) Ab.{u}) (n : ℕ)
    (R : slice U) : Ab.{u + 1} :=
  liftAb.obj ((L.pullback (components.map (chosenRefinement R).val.down.diagonal)).cohomology n)

/-- Replace the groups of a diagram via specified isomorphisms. -/
def reframeDiagram {I C : Type*} [Category* I] [Category* C]
    (D : I ⥤ C) (B : I → C) (e : ∀ i, B i ≅ D.obj i) : I ⥤ C where
  obj := B
  map {i j} f := (e i).hom ≫ D.map f ≫ (e j).inv
  map_id i := by rw [D.map_id, Category.id_comp, Iso.hom_inv_id]
  map_comp f g := by
    rw [D.map_comp, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]

/-- Comparison after replacing the groups of a diagram. -/
def reframeIso {I C : Type*} [Category* I] [Category* C]
    (D : I ⥤ C) (B : I → C) (e : ∀ i, B i ≅ D.obj i) :
    reframeDiagram D B e ≅ D :=
  NatIso.ofComponents e (by
    intro i j f
    change ((e i).hom ≫ D.map f ≫ (e j).inv) ≫ (e j).hom = _
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl)

/-- The cohomology diagram with local coefficients on the pointed stages. -/
def localDiagram : (slice U)ᵒᵖ ⥤ Ab.{u + 1} :=
  reframeDiagram (sectionDiagram U M.sheaf n) (fun R ↦ localGroup L n R.unop)
    fun R ↦ M.sectionIso (chosenRefinement R.unop).val n

/-- The geometric realization identifies the diagram with section cohomology. -/
def localDiagramIso : localDiagram M n ≅ sectionDiagram U M.sheaf n :=
  reframeIso (sectionDiagram U M.sheaf n) (fun R ↦ localGroup L n R.unop)
    fun R ↦ M.sectionIso (chosenRefinement R.unop).val n

variable [(components.obj X).IsPreconnected]

/-- The transition is the ordinary pullback followed by the unique change
of coefficients fixing the fiber at the marked point. The formula holds
for every strict representative of the arrow. -/
theorem localDiagram_map {R S : slice U} (f : R ⟶ S) (g : R.left.as ⟶ S.left.as)
    (hg : (quotient x).map g = f.left)
    (d : L.pullback (components.map (g ≫ chosenRefinement S).val.down.diagonal) ≅
      L.pullback (components.map (chosenRefinement R).val.down.diagonal))
    (hd : LocalSystem.IsMarkedIso (map_vertex (g ≫ chosenRefinement S))
      (map_vertex (chosenRefinement R)) d) :
    (localDiagram M n).map f.op =
      (liftedCosimplicialCohomology n).map
        (L.pullAlong (components.map g.val.down.diagonal)
          (comp_components (chosenRefinement S) g)) ≫
        (liftedLocalCohomology _ n).map d.hom := by
  let e := M.sectionIso (chosenRefinement R).val n
  apply (cancel_mono e.hom).mp
  refine ((localDiagramIso M n).hom.naturality f.op).trans ?_
  refine (congrArg ((M.sectionIso (chosenRefinement S).val n).hom ≫ ·)
    (sectionDiagram_map M.sheaf n f g hg)).trans ?_
  exact (M.sectionIso_marked (chosenRefinement S) (chosenRefinement R) g n d hd).symm.trans
    (Category.assoc _ _ _).symm

end EtaleHomotopy.PointedHR
