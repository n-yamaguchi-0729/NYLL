/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.Sheaf
public import Nyll.EtaleHomotopy.Site.SectionsLimit
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-!
# Global sections of étale sheaves on a simplicial scheme

The global sections functor is the equalizer of the cofaces between
sections on the whole zero- and one-simplices. For abelian sheaves this
identifies the global sections functor with the kernel of their
difference, as in Friedlander, *Étale Homotopy of Simplicial Schemes*,
Definition 2.3.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

open CategoryTheory.Limits Opposite EtaleOpen
open scoped Simplicial

noncomputable section

variable (X : SimplicialObject Scheme.{u}) (C : Type*) [Category* C]

/-- The functor evaluating a sheaf on the identity étale open in degree `n`. -/
abbrev wholeSections (n : ℕ) : Sheaf (etaleTopology X) C ⥤ C :=
  (sheafSections (etaleTopology X) C).obj (op ((whole X).obj (op ⦋n⦌)))

/-- The two natural coface maps between whole-level sections. -/
abbrev cofaceNatTrans (i : Fin 2) : wholeSections X C 0 ⟶ wholeSections X C 1 :=
  (sheafSections (etaleTopology X) C).map (face X i).op

variable [HasWeakSheafify (etaleTopology X) C] [HasGlobalSectionsFunctor (etaleTopology X) C]

/-- Restriction of global sections to degree zero gives the canonical fork. -/
def globalSectionsFork : Fork (cofaceNatTrans X C 0) (cofaceNatTrans X C 1) :=
  Fork.ofι (Sheaf.natTransΓRes (etaleTopology X) C (op ((whole X).obj (op ⦋0⦌)))) (by
    apply NatTrans.ext
    funext F
    exact (F.ΓRes_map (face X 0).op).trans (F.ΓRes_map (face X 1).op).symm)

/-- The global sections fork is a limit in the functor category. -/
def globalSectionsForkIsLimit : IsLimit (globalSectionsFork X C) := by
  apply evaluationJointlyReflectsLimits
  intro F
  unfold globalSectionsFork
  exact (isLimitMapConeForkEquiv _ _).invFun (Sections.isLimitFork F.obj F.isLimitConeΓ)

/-- Global sections are naturally the equalizer of the two coface maps. -/
def globalSectionsIsoEqualizer [HasEqualizers C] :
    Sheaf.Γ (etaleTopology X) C ≅ equalizer (cofaceNatTrans X C 0) (cofaceNatTrans X C 1) :=
  (globalSectionsForkIsLimit X C).conePointUniqueUpToIso (limit.isLimit _)

/-- For additive coefficients, the global sections functor is naturally
the kernel of the difference of the coface maps. -/
def globalSectionsIsoKernel [Preadditive C] [HasEqualizers C] :
    Sheaf.Γ (etaleTopology X) C ≅ kernel (cofaceNatTrans X C 0 - cofaceNatTrans X C 1) :=
  (Preadditive.isLimitKernelForkOfFork (globalSectionsForkIsLimit X C)).conePointUniqueUpToIso
    (limit.isLimit _)

variable {X C}

/-- The objectwise equalizer formula, without the functor-category
equalizer on the right. -/
def sectionsIsoEqualizer [HasEqualizers C] (F : Sheaf (etaleTopology X) C) :
    (Sheaf.Γ (etaleTopology X) C).obj F ≅ equalizer (coface F.obj 0) (coface F.obj 1) :=
  (Sections.isLimitFork F.obj F.isLimitConeΓ).conePointUniqueUpToIso
    (limit.isLimit _)

/-- For additive coefficients the section object is the kernel of the
difference of the two restrictions. -/
def sectionsIsoKernel [Preadditive C] [HasKernels C] (F : Sheaf (etaleTopology X) C) :
    (Sheaf.Γ (etaleTopology X) C).obj F ≅ kernel (coface F.obj 0 - coface F.obj 1) :=
  (Preadditive.isLimitKernelForkOfFork
    (Sections.isLimitFork F.obj F.isLimitConeΓ)).conePointUniqueUpToIso (limit.isLimit _)

end

end EtaleHomotopy
