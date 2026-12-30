/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.RefinementSimplicialAugmentation

/-!
# The cohomology diagram of a simplicial hypercover

The cohomology of the section complex descends to the homotopy category.
In degree zero we identify the entire diagram with the constant diagram
of global sections. For an injective sheaf all higher diagrams vanish.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy

variable {X : SimplicialObject Scheme.{u}} {F G : AbelianSheaf X}

namespace SimplicialHypercover

variable (U : SimplicialHypercover X)

/-- The diagonal section complex of an injective sheaf is exact in positive degrees. -/
theorem sectionCochains_exactAt_succ (I : AbelianSheaf X) [Injective I] (n : ℕ) :
    ((sectionCochains I.obj).obj (op U)).ExactAt (n + 1) := by
  have := U.sectionAugmentation_quasiIso I
  exact (quasiIsoAt_iff_exactAt (U.sectionAugmentation I) (n + 1)
    (wholeCochains_exactAt_succ I n)).mp inferInstance

/-- Global sections are precisely the degree-zero classes on the diagonal. -/
def sectionCochainsZeroIso (F : AbelianSheaf X) :
    (Sheaf.Γ (etaleTopology X) Ab.{u + 1}).obj F ≅
      ((sectionCochains F.obj).obj (op U)).homology 0 := by
  have := (quasiIsoAt_iff_isIso_homologyMap _ _).mp (U.sectionAugmentation_zero F)
  exact wholeCochainsZeroIso F ≪≫ asIso (HomologicalComplex.homologyMap
    (U.sectionAugmentation F) 0)

@[reassoc]
theorem sectionCochainsZeroIso_refinement (F : AbelianSheaf X)
    {U V : SimplicialHypercover X} (φ : U ⟶ V) :
    (V.sectionCochainsZeroIso F).hom ≫
      HomologicalComplex.homologyMap ((sectionCochains F.obj).map φ.op) 0 =
        (U.sectionCochainsZeroIso F).hom := by
  unfold sectionCochainsZeroIso
  rw [Iso.trans_hom, Iso.trans_hom, asIso_hom, asIso_hom, Category.assoc,
    ← HomologicalComplex.homologyMap_comp, sectionAugmentation_refinement]

@[reassoc]
theorem sectionCochainsZeroIso_coefficients (f : F ⟶ G) :
    (U.sectionCochainsZeroIso F).hom ≫
      HomologicalComplex.homologyMap ((sectionCochainsMap f.hom).app (op U)) 0 =
        (Sheaf.Γ (etaleTopology X) Ab.{u + 1}).map f ≫ (U.sectionCochainsZeroIso G).hom := by
  unfold sectionCochainsZeroIso
  rw [Iso.trans_hom, Iso.trans_hom, asIso_hom, asIso_hom, Category.assoc,
    ← HomologicalComplex.homologyMap_comp, sectionAugmentation_naturality,
    HomologicalComplex.homologyMap_comp, wholeCochainsZeroIso_naturality_assoc]

end SimplicialHypercover

namespace SimplicialHR

/-- The cohomology of alternating diagonal sections, indexed by homotopy classes
of simplicial hypercovers. -/
abbrev sectionCohomology (F : (EtaleOpen X)ᵒᵖ ⥤ Ab.{u + 1}) (n : ℕ) :
    (SimplicialHR X)ᵒᵖ ⥤ Ab.{u + 1} :=
  (SimplicialHypercover.presheafRefinementComplex X Ab.{u + 1}).cohomology n F

/-- The degree-zero diagram is canonically constant. -/
def sectionCohomologyZeroIso (F : AbelianSheaf X) :
    (Functor.const (SimplicialHR X)ᵒᵖ).obj ((Sheaf.Γ (etaleTopology X) Ab.{u + 1}).obj F) ≅
      sectionCohomology F.obj 0 :=
  NatIso.ofComponents (fun U ↦ U.unop.as.sectionCochainsZeroIso F) (by
    intro U V f
    obtain ⟨φ, hφ⟩ := (quotient X).map_surjective (X := V.unop.as) (Y := U.unop.as) f.unop
    have e : f = ((quotient X).map φ).op := Quiver.Hom.unop_inj hφ.symm
    rw [e]
    exact (Category.id_comp _).trans
      (SimplicialHypercover.sectionCochainsZeroIso_refinement F φ).symm)

/-- Positive cohomology diagrams of injectives vanish objectwise. -/
theorem sectionCohomology_isZero (I : AbelianSheaf X) [Injective I] (n : ℕ) :
    IsZero (sectionCohomology I.obj (n + 1)) :=
  (Functor.isZero_iff _).mpr fun U ↦ (U.unop.as.sectionCochains_exactAt_succ I n).isZero_homology

end SimplicialHR

end EtaleHomotopy
