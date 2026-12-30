/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.EtaleSpectralSequence
public import Nyll.EtaleHomotopy.Site.ExtConvergence

/-!
# Naturality of the spectral sequence in the abelian sheaf

The first-page formula and convergence of the simplicial étale
spectral sequence are natural isomorphisms as the coefficients vary.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

open CategoryTheory.Abelian CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

variable (X : SimplicialObject Scheme.{u})

/-- The cohomological spectral sequence, functorially in the coefficient sheaf. -/
abbrev etaleSpectralSequenceFunctor :
    AbelianSheaf X ⥤ CohomologicalSpectralSequence Ab.{u + 1} 1 :=
  (integerResolution X).extSpectralSequenceFunctor

/-- A fixed term of this spectral sequence as a functor of the coefficient sheaf. -/
abbrev etaleTerm (r : ℤ) (hr : 1 ≤ r) (x : ℤ × ℤ) : AbelianSheaf X ⥤ Ab.{u + 1} :=
  (integerResolution X).termFunctor r hr x

/-- Functorial description of the first page by cohomology of the levels. -/
def etaleFirstPageNatIso (p q : ℕ) : etaleTerm X 1 (by omega) (p, q) ≅
    restrictSheaf X (op ⦋p⦌) Ab.{u + 1} ⋙ levelCohomology (X _⦋p⦌) q :=
  let e := (extFunctor.{u + 1} q).mapIso
    (SimplexResolution.termIsoExtension X (AddCommGrpCat.of (ULift.{u + 1} ℤ)) p).symm.op
  let c : (extFunctor.{u + 1} q).obj (op (extendedIntegers X (op ⦋p⦌))) ≅
      restrictSheaf X (op ⦋p⦌) Ab.{u + 1} ⋙ levelCohomology (X _⦋p⦌) q :=
    NatIso.ofComponents (fun F ↦
      (extensionCohomologyEquiv (op ⦋p⦌) F q).toAddCommGrpIso) (by
        intro F G f
        apply ConcreteCategory.hom_ext
        exact extensionCohomologyEquiv_naturality (op ⦋p⦌) f q)
  e ≪≫ c

/-- The associated graded of étale cohomology as a functor of the sheaf. -/
abbrev etaleGradedFunctor (n p : ℕ) : AbelianSheaf X ⥤ Ab.{u + 1} :=
  (integerResolution X).extGradedFunctor n p

/-- Convergence is natural with respect to morphisms of coefficient sheaves. -/
def etaleConvergenceNatIso (p q : ℕ) (r : ℤ) (hp : (p : ℤ) < r) (hq : (q : ℤ) + 1 < r) :
    etaleGradedFunctor X (p + q) p ≅ etaleTerm X r (by omega) (p, q) :=
  (integerResolution X).extConvergenceNatIso p q r hp hq

variable {X}

/-- The usual map in étale cohomology respects the abutment filtration. -/
theorem etaleFiltration_map {F G : AbelianSheaf X} (f : F ⟶ G) (n p : ℕ)
    {a : F.H.{u + 1} n} (ha : a ∈ etaleFiltration F n p) :
    Sheaf.H.map f n a ∈ etaleFiltration G n p :=
  (integerResolution X).extFiltration_map f n p ha

end

end EtaleHomotopy
