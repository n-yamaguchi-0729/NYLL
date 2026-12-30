/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.GlobalSections
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences

/-!
# Abelian sheaves and degree-zero étale cohomology

The category of abelian sheaves on the étale site of a diagram is
Grothendieck abelian and hence has enough injectives. We use the existing
Ext definition of sheaf cohomology and, for simplicial schemes, identify the zeroth
cohomology functor with the kernel of the difference of the first two cofaces.
See Friedlander, *Étale Homotopy of Simplicial Schemes*, Proposition 2.2
and Definition 2.3.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {J : Type} [SmallCategory J]

open CategoryTheory.Limits CategoryTheory.Abelian

noncomputable section

section

variable (X : J ⥤ Scheme.{u})

/-- Abelian sheaves on the étale category, with coefficient universe
large enough for all covers of this site. -/
abbrev AbelianSheaf := Sheaf (etaleTopology X) Ab.{u + 1}

instance : IsGrothendieckAbelian.{u + 1} (AbelianSheaf X) := by
  have : EssentiallySmall.{u + 1} (EtaleOpen X) := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall (etaleTopology X) Ab.{u + 1}

/-- The étale cohomology functor of the diagram. It is computed
by Ext from the constant integer sheaf. -/
abbrev cohomology (n : ℕ) : AbelianSheaf X ⥤ Ab.{u + 1} :=
  Sheaf.functorH.{u + 1, u + 1, u, u + 1} (etaleTopology X) n

end

variable {X : SimplicialObject Scheme.{u}}

/-- Zeroth cohomology is the abelian group of global sections. -/
def cohomologyZeroEquiv (F : AbelianSheaf X) :
    F.H.{u + 1} 0 ≃+ (Sheaf.Γ (etaleTopology X) Ab.{u + 1}).obj F :=
  AddEquiv.trans Ext.addEquiv₀ <|
    AddEquiv.trans ((constantSheafΓAdj (etaleTopology X) Ab.{u + 1}).homAddEquiv _ F)
      (AddCommGrpCat.uliftZMultiplesAddEquiv _)

/-- Compatibility of the degree-zero comparison with maps of coefficients. -/
theorem cohomologyZeroEquiv_naturality {F G : AbelianSheaf X} (f : F ⟶ G) (x : F.H.{u + 1} 0) :
    (Sheaf.Γ (etaleTopology X) Ab.{u + 1}).map f (cohomologyZeroEquiv F x) =
      cohomologyZeroEquiv G (Sheaf.H.map f 0 x) := by
  simp only [cohomologyZeroEquiv, AddEquiv.trans_apply, Sheaf.H.addEquiv₀_map,
    Adjunction.homAddEquiv_apply, Adjunction.homEquiv_naturality_right]
  rfl

variable (X)

/-- Functorial comparison of zeroth étale cohomology with global sections. -/
def cohomologyZeroIsoGamma : cohomology X 0 ≅ Sheaf.Γ (etaleTopology X) Ab.{u + 1} :=
  NatIso.ofComponents (fun F : AbelianSheaf X ↦ (cohomologyZeroEquiv F).toAddCommGrpIso) (by
    intro F G f
    ext x
    exact (cohomologyZeroEquiv_naturality f x).symm)

/-- The two-face kernel computes zeroth étale cohomology. -/
def cohomologyZeroIsoKernel :
    cohomology X 0 ≅ kernel (cofaceNatTrans X Ab.{u + 1} 0 - cofaceNatTrans X Ab.{u + 1} 1) :=
  cohomologyZeroIsoGamma X ≪≫ globalSectionsIsoKernel X Ab.{u + 1}

end

end EtaleHomotopy
