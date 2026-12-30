/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.RefinementSimplicialStage
public import Nyll.EtaleHomotopy.Hypercover.Cofiltered
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Connected

/-!
# Filtered colimits of diagonal cohomology

Both the full refinement diagram and the diagram coming from rigid
hypercovers are cofiltered. The same degree-zero identification works
in either case, and is compatible with the canonical map of colimits.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy.SimplicialHR

open SimplicialHypercover

variable {X : SimplicialObject Scheme.{u}} {J : Type (u + 1)} [SmallCategory J]
  (a : J ⥤ SimplicialHR X)

/-- Cohomology of the section complexes in a diagram of simplicial hypercovers. -/
def cohomologyAlong (n : ℕ) : AbelianSheaf X ⥤ Ab.{u + 1} :=
  sheafToPresheaf (etaleTopology X) Ab.{u + 1} ⋙
    (presheafRefinementComplex X Ab.{u + 1}).cohomologyFunctor n ⋙
    (Functor.whiskeringLeft _ _ _).obj a.op ⋙ colim

variable (F : AbelianSheaf X) (n : ℕ)

/-- The map into the colimit at a chosen index. -/
def cohomologyι (j : J) :
    (sectionCohomology F.obj n).obj (op (a.obj j)) ⟶ (cohomologyAlong a n).obj F :=
  colimit.ι (a.op ⋙ sectionCohomology F.obj n) (op j)

@[reassoc]
theorem cohomologyι_refinement {i j : J} (φ : i ⟶ j) :
    (sectionCohomology F.obj n).map (a.map φ).op ≫ cohomologyι a F n i =
      cohomologyι a F n j :=
  colimit.w (a.op ⋙ sectionCohomology F.obj n) φ.op

@[reassoc]
theorem cohomologyι_naturality {F G : AbelianSheaf X} (f : F ⟶ G) (j : J) :
    cohomologyι a F n j ≫ (cohomologyAlong a n).map f =
      HomologicalComplex.homologyMap ((sectionCochainsMap f.hom).app (op (a.obj j).as)) n ≫
        cohomologyι a G n j :=
  ι_colimMap (Functor.whiskerLeft a.op
    ((presheafRefinementComplex X Ab.{u + 1}).cohomologyMap n f.hom)) (op j)

/-- Positive cohomology of injectives vanishes for any indexing diagram. -/
theorem cohomologyAlong_isZero (I : AbelianSheaf X) [Injective I] (n : ℕ) :
    IsZero ((cohomologyAlong a (n + 1)).obj I) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply colimit.hom_ext (F := a.op ⋙ sectionCohomology I.obj (n + 1))
  intro j
  exact ((Functor.isZero_iff _).mp (sectionCohomology_isZero I n) (a.op.obj j)).eq_of_src _ _

variable [IsCofiltered J]

attribute [local instance] IsFiltered.isConnected

/-- Identifying the degree-zero colimit with global sections. -/
def colimitZeroIso :
    (cohomologyAlong a 0).obj F ≅ (Sheaf.Γ (etaleTopology X) Ab.{u + 1}).obj F :=
  colim.mapIso (Functor.isoWhiskerLeft a.op (sectionCohomologyZeroIso F).symm) ≪≫
    (colimit.isColimit _).coconePointUniqueUpToIso
      (isColimitConstCocone Jᵒᵖ ((Sheaf.Γ (etaleTopology X) Ab.{u + 1}).obj F))

/-- Individual classes go to their unique descended global sections. -/
@[reassoc]
theorem cohomologyι_colimitZeroIso (j : J) :
    cohomologyι a F 0 j ≫ (colimitZeroIso a F).hom =
      ((a.obj j).as.sectionCochainsZeroIso F).inv := by
  let A := (Sheaf.Γ (etaleTopology X) Ab.{u + 1}).obj F
  let D := (Functor.const Jᵒᵖ).obj A
  let e := (colimit.isColimit D).coconePointUniqueUpToIso (isColimitConstCocone Jᵒᵖ A)
  have h : colimit.ι D (op j) ≫ e.hom = 𝟙 A :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit D)
      (isColimitConstCocone Jᵒᵖ A) (op j)
  change colimit.ι _ (op j) ≫ colim.map (Functor.whiskerLeft a.op
    (sectionCohomologyZeroIso F).inv) ≫ e.hom = _
  erw [colimit.ι_map_assoc, h, Category.comp_id]
  rfl

@[reassoc]
theorem colimitZeroIso_naturality {F G : AbelianSheaf X} (f : F ⟶ G) :
    (cohomologyAlong a 0).map f ≫ (colimitZeroIso a G).hom =
      (colimitZeroIso a F).hom ≫ (Sheaf.Γ (etaleTopology X) Ab.{u + 1}).map f := by
  apply colimit.hom_ext (F := a.op ⋙ sectionCohomology F.obj 0)
  intro j
  change cohomologyι a F 0 j.unop ≫ (cohomologyAlong a 0).map f ≫ (colimitZeroIso a G).hom =
    cohomologyι a F 0 j.unop ≫ (colimitZeroIso a F).hom ≫
      (Sheaf.Γ (etaleTopology X) Ab.{u + 1}).map f
  rw [cohomologyι_naturality_assoc a 0 f j.unop, cohomologyι_colimitZeroIso_assoc a F j.unop]
  erw [Category.assoc, cohomologyι_colimitZeroIso a G j.unop]
  apply (cancel_epi ((a.obj j.unop).as.sectionCochainsZeroIso F).hom).mp
  erw [sectionCochainsZeroIso_coefficients_assoc, Iso.hom_inv_id,
    Category.comp_id, Iso.hom_inv_id_assoc]

/-- The canonical degree-zero comparison with étale cohomology. -/
def cohomologyAlongZeroIso : cohomologyAlong a 0 ≅ cohomology X 0 :=
  NatIso.ofComponents (fun F ↦ colimitZeroIso a F) (fun f ↦ colimitZeroIso_naturality a f) ≪≫
    (cohomologyZeroIsoGamma X).symm

/-- The map to the full refinement diagram preserves the global section
represented by each degree-zero class. -/
@[reassoc]
theorem pre_colimitZeroIso :
    colimit.pre (sectionCohomology F.obj 0) a.op ≫ (colimitZeroIso (𝟭 _) F).hom =
      (colimitZeroIso a F).hom := by
  apply colimit.hom_ext (F := a.op ⋙ sectionCohomology F.obj 0)
  intro j
  refine (colimit.ι_pre_assoc (sectionCohomology F.obj 0) a.op j
    (colimitZeroIso (𝟭 _) F).hom).trans ?_
  exact (cohomologyι_colimitZeroIso (𝟭 _) F (a.obj j.unop)).trans
    (cohomologyι_colimitZeroIso a F j.unop).symm

/-- Reindexing a cofiltered diagram of section cohomology preserves degree zero. -/
theorem isIso_pre_zero : IsIso (colimit.pre (sectionCohomology F.obj 0) a.op) := by
  have h := (Iso.comp_inv_eq _).mpr (pre_colimitZeroIso a F).symm
  rw [← h]
  exact inferInstanceAs (IsIso ((colimitZeroIso a F).hom ≫ (colimitZeroIso (𝟭 _) F).inv))

end EtaleHomotopy.SimplicialHR
