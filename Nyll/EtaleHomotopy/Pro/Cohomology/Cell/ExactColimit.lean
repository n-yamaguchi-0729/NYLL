/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic

/-!
# Exact colimits of quasi-isomorphisms

A diagram of complexes is regarded as a complex in the functor
category. In that category quasi-isomorphisms are detected by evaluation.
Applying an exact colimit functor then gives a quasi-isomorphism on the
colimit complexes.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe v s w t

namespace EtaleHomotopy.Cell

variable {C : Type s} [Category.{v} C] [Abelian C] {J : Type t} [Category.{w} J]
  (F : J ⥤ ChainComplex C ℕ)

/-- Regard a diagram of chain complexes as a chain complex of diagrams. -/
def diagramComplex : ChainComplex (J ⥤ C) ℕ where
  X n := F ⋙ eval _ _ n
  d i j := Functor.whiskerLeft F (dNatTrans _ _ i j)
  shape i j hij := NatTrans.ext (funext fun k ↦ (F.obj k).shape i j hij)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun a ↦ (F.obj a).d_comp_d i j k)

variable {F} {G : J ⥤ ChainComplex C ℕ} (φ : F ⟶ G)

/-- A natural transformation of diagrams gives a chain map in the functor category. -/
def diagramComplexMap : diagramComplex F ⟶ diagramComplex G where
  f n := Functor.whiskerRight φ (eval _ _ n)
  comm' i j _ := NatTrans.ext (funext fun a ↦ (φ.app a).comm i j)

/-- Objectwise quasi-isomorphisms are quasi-isomorphisms in the functor category. -/
theorem quasiIso_diagramComplexMap (h : ∀ j, QuasiIso (φ.app j)) :
    QuasiIso (diagramComplexMap φ) :=
  (HomologicalComplex.quasiIso_iff_evaluation _).mpr h

variable [HasColimitsOfShape J C]

/-- A colimit cocone obtained by applying colimit to the complex of diagrams. -/
def diagramCocone (F : J ⥤ ChainComplex C ℕ) : Cocone F where
  pt := (colim.mapHomologicalComplex (ComplexShape.down ℕ)).obj (diagramComplex F)
  ι :=
    { app := fun a ↦
        { f := fun n ↦ colimit.ι ((diagramComplex F).X n) a
          comm' := fun i j _ ↦ ι_colimMap ((diagramComplex F).d i j) a }
      naturality := fun {a b} f ↦ by
        ext n
        exact (colimit.w ((diagramComplex F).X n) f).trans (Category.comp_id _).symm }

/-- The degreewise colimits compute the colimit in chain complexes. -/
def diagramIsColimit (F : J ⥤ ChainComplex C ℕ) : IsColimit (diagramCocone F) :=
  isColimitOfEval F _ fun n ↦ colimit.isColimit ((diagramComplex F).X n)

private theorem diagramMap_fac (j : J) :
    (diagramCocone F).ι.app j ≫
        (colim.mapHomologicalComplex (ComplexShape.down ℕ)).map (diagramComplexMap φ) =
      φ.app j ≫ (diagramCocone G).ι.app j := by
  ext n
  exact ι_colimMap ((diagramComplexMap φ).f n) j

/-- A map of colimit cocones that is a quasi-isomorphism at each stage
is a quasi-isomorphism on the colimits if colimits of this shape are exact. -/
theorem quasiIso_colimit [HasExactColimitsOfShape J C] (h : ∀ j, QuasiIso (φ.app j))
    {cF : Cocone F} {cG : Cocone G} (hcF : IsColimit cF) (hcG : IsColimit cG)
    (ψ : cF.pt ⟶ cG.pt) (e : ∀ j, cF.ι.app j ≫ ψ = φ.app j ≫ cG.ι.app j) :
    QuasiIso ψ := by
  let Φ := (colim.mapHomologicalComplex (ComplexShape.down ℕ)).map (diagramComplexMap φ)
  have := quasiIso_diagramComplexMap φ h
  have hΦ : QuasiIso Φ := inferInstanceAs
    (QuasiIso ((colim.mapHomologicalComplex (ComplexShape.down ℕ)).map (diagramComplexMap φ)))
  refine (quasiIso_iff_of_arrow_mk_iso Φ ψ (Arrow.isoMk
    ((diagramIsColimit F).coconePointUniqueUpToIso hcF)
    ((diagramIsColimit G).coconePointUniqueUpToIso hcG) ?_)).mp hΦ
  apply (diagramIsColimit F).hom_ext
  intro j
  change (diagramCocone F).ι.app j ≫ _ ≫ ψ =
    (diagramCocone F).ι.app j ≫ Φ ≫ _
  erw [← Category.assoc, IsColimit.comp_coconePointUniqueUpToIso_hom, e, ← Category.assoc,
    show (diagramCocone F).ι.app j ≫ Φ = _ from diagramMap_fac φ j, Category.assoc,
    IsColimit.comp_coconePointUniqueUpToIso_hom]

end EtaleHomotopy.Cell
