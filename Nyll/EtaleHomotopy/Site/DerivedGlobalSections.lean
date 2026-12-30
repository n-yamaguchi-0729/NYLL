/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.DerivedSections
public import Nyll.EtaleHomotopy.Site.Cohomology

/-!
# Ext and the right derived functors of the two-face kernel

Friedlander, *Étale Homotopy of Simplicial Schemes*, Definition 2.3
gives two descriptions of étale cohomology. We identify them by natural
isomorphisms in every degree.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

open CategoryTheory.Limits

noncomputable section

variable (X : SimplicialObject Scheme.{u})

/-- Abelian global sections. -/
abbrev abelianSections : AbelianSheaf X ⥤ Ab.{u + 1} := Sheaf.Γ (etaleTopology X) _

/-- Kernel of the alternating sum of the two cofaces out of degree zero. -/
abbrev faceKernel : AbelianSheaf X ⥤ Ab.{u + 1} :=
  kernel (cofaceNatTrans X Ab.{u + 1} 0 - cofaceNatTrans X Ab.{u + 1} 1)

instance : (abelianSections X).Additive :=
  Functor.additive_of_iso (cohomologyZeroIsoGamma X)

instance : (faceKernel X).Additive :=
  Functor.additive_of_iso (cohomologyZeroIsoKernel X)

instance : PreservesFiniteLimits (faceKernel X) :=
  preservesFiniteLimits_of_natIso (globalSectionsIsoKernel X Ab.{u + 1})

/-- Étale cohomology defined by Ext is naturally isomorphic to the right
derived functors of global sections. -/
def cohomologyIsoDerivedSections (n : ℕ) :
    cohomology X n ≅ (abelianSections X).rightDerived n :=
  Resolution.derivedOfZero (cohomologyZeroIsoGamma X) n

/-- The right derived functors of the two-face kernel compute étale
cohomology of the simplicial scheme, naturally in the coefficients. -/
def cohomologyIsoDerivedKernel (n : ℕ) :
    cohomology X n ≅ (faceKernel X).rightDerived n :=
  Resolution.derivedOfZero (cohomologyZeroIsoKernel X) n

variable {X} {F : AbelianSheaf X}

/-- Compute cohomology from any chosen injective resolution. -/
def cohomologyIsoResolution (I : InjectiveResolution F) (n : ℕ) :
    (cohomology X n).obj F ≅
      (Resolution.mapped (abelianSections X) I.cocomplex).homology n :=
  Resolution.computedBy (cohomologyZeroIsoGamma X) I n

end

end EtaleHomotopy
