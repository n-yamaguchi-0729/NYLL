/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.RefinementZero
public import Nyll.EtaleHomotopy.Hypercover.Cofiltered
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Connected

/-!
# Degree-zero comparison after refinement

The degree-zero isomorphism is compatible with both refinements and
coefficient maps. Since the hypercover index category is cofiltered,
the filtered colimit of degree-zero cohomology is naturally isomorphic
to étale cohomology in degree zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy

variable {X : Scheme.{u}} {F G : LevelSheaf X}

namespace Hypercover

variable {U V : Hypercover X}

private theorem homologyMap_zero_eq_of_comp {K L : CochainComplex Ab.{u + 1} ℕ}
    {A B : Ab.{u + 1}} (f : K ⟶ L) (g : A ⟶ B)
    (e : A ⟶ K.homology 0) (e' : B ⟶ L.homology 0)
    (h : (e ≫ K.isoHomologyπ₀.inv ≫ K.iCycles 0) ≫ f.f 0 =
      g ≫ e' ≫ L.isoHomologyπ₀.inv ≫ L.iCycles 0) :
    e ≫ HomologicalComplex.homologyMap f 0 = g ≫ e' := by
  apply (cancel_mono (L.isoHomologyπ₀.inv ≫ L.iCycles 0)).mp
  rw [Category.assoc, CochainComplex.isoHomologyπ₀_inv_naturality_assoc,
    HomologicalComplex.cyclesMap_i, Category.assoc g]
  simpa only [Category.assoc] using h

/-- Compatibility in degree zero follows from compatibility on vertices. -/
theorem sectionCochainsZeroIso_naturality
    (f : (sectionCochains F.obj).obj (op U) ⟶ (sectionCochains G.obj).obj (op V))
    (g : (levelSections X).obj F ⟶ (levelSections X).obj G)
    (h : U.sectionAugmentation F ≫ f.f 0 = g ≫ V.sectionAugmentation G) :
    (U.sectionCochainsZeroIso F).hom ≫ HomologicalComplex.homologyMap f 0 =
      g ≫ (V.sectionCochainsZeroIso G).hom := by
  apply homologyMap_zero_eq_of_comp
  rw [sectionCochainsZeroIso_hom, sectionCochainsZeroIso_hom]
  exact h

/-- The comparison with global sections is invariant under refinement. -/
@[reassoc]
theorem sectionCochainsZeroIso_refinement (F : LevelSheaf X) (φ : U ⟶ V) :
    (V.sectionCochainsZeroIso F).hom ≫
      HomologicalComplex.homologyMap ((sectionCochains F.obj).map φ.op) 0 =
        (U.sectionCochainsZeroIso F).hom := by
  refine (sectionCochainsZeroIso_naturality (U := V) (V := U) _ (𝟙 _) ?_).trans
    (Category.id_comp _)
  unfold sectionAugmentation
  erw [sectionCochains_map_f, Category.id_comp, ← F.obj.map_comp]
  exact congrArg F.obj.map (Quiver.Hom.unop_inj ((isTerminalIdentity X).hom_ext _ _))

/-- The comparison with global sections is natural in the sheaf. -/
@[reassoc]
theorem sectionCochainsZeroIso_coefficients (U : Hypercover X) (f : F ⟶ G) :
    (U.sectionCochainsZeroIso F).hom ≫
      HomologicalComplex.homologyMap ((sectionCochainsMap f.hom).app (op U)) 0 =
        (levelSections X).map f ≫ (U.sectionCochainsZeroIso G).hom :=
  sectionCochainsZeroIso_naturality _ _ (f.hom.naturality
    ((isTerminalIdentity X).from (U.levelOpen 0)).op)

end Hypercover

namespace HR

variable (F)

/-- All degree-zero sections diagrams are naturally constant. -/
def sectionCohomologyZeroIso :
    (Functor.const (HR X)ᵒᵖ).obj ((levelSections X).obj F) ≅ sectionCohomology F.obj 0 :=
  NatIso.ofComponents (fun U ↦ U.unop.as.sectionCochainsZeroIso F) (by
    intro U V f
    obtain ⟨φ, hφ⟩ := (quotient X).map_surjective (X := V.unop.as) (Y := U.unop.as) f.unop
    have e : f = ((quotient X).map φ).op := Quiver.Hom.unop_inj hφ.symm
    rw [e]
    exact (Category.id_comp _).trans (Hypercover.sectionCochainsZeroIso_refinement F φ).symm)

attribute [local instance] IsFiltered.isConnected

/-- The colimit comparison for a single sheaf. -/
def colimitZeroIso :
    (hypercoverCohomology X 0).obj F ≅ (levelSections X).obj F :=
  colim.mapIso (sectionCohomologyZeroIso F).symm ≪≫
    (colimit.isColimit _).coconePointUniqueUpToIso
      (isColimitConstCocone (HR X)ᵒᵖ ((levelSections X).obj F))

/-- A class represented on a chosen hypercover corresponds to its unique
descended global section. -/
@[reassoc]
theorem cohomologyι_colimitZeroIso (U : HR X) :
    cohomologyι F 0 U ≫ (colimitZeroIso F).hom = (U.as.sectionCochainsZeroIso F).inv := by
  let A := (levelSections X).obj F
  let D := (Functor.const (HR X)ᵒᵖ).obj A
  let e := (colimit.isColimit D).coconePointUniqueUpToIso (isColimitConstCocone (HR X)ᵒᵖ A)
  have h : colimit.ι D (op U) ≫ e.hom = 𝟙 A :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit D)
      (isColimitConstCocone (HR X)ᵒᵖ A) (op U)
  change colimit.ι _ (op U) ≫ colim.map (sectionCohomologyZeroIso F).inv ≫ e.hom = _
  erw [colimit.ι_map_assoc, h, Category.comp_id]
  rfl

variable {F}

@[reassoc]
theorem colimitZeroIso_naturality (f : F ⟶ G) :
    (hypercoverCohomology X 0).map f ≫ (colimitZeroIso G).hom =
      (colimitZeroIso F).hom ≫ (levelSections X).map f := by
  apply colimit.hom_ext (F := sectionCohomology F.obj 0)
  intro U
  erw [cohomologyι_naturality_assoc, cohomologyι_colimitZeroIso,
    cohomologyι_colimitZeroIso_assoc]
  apply (cancel_epi (U.unop.as.sectionCochainsZeroIso F).hom).mp
  erw [Hypercover.sectionCochainsZeroIso_coefficients_assoc, Iso.hom_inv_id,
    Category.comp_id, Iso.hom_inv_id_assoc]
  rfl

end HR

/-- The degree-zero case of Friedlander's hypercover comparison,
natural in abelian étale sheaves. -/
def hypercoverCohomologyZeroIso (X : Scheme.{u}) :
    hypercoverCohomology X 0 ≅ levelCohomology X 0 :=
  NatIso.ofComponents HR.colimitZeroIso (fun f ↦ HR.colimitZeroIso_naturality f) ≪≫
    (levelCohomologyZeroIso X).symm

end EtaleHomotopy
