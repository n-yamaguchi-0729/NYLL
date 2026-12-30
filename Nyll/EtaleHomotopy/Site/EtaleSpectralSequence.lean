/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.ExtSpectralSequence
public import Nyll.EtaleHomotopy.Site.ExtensionCohomology
public import Nyll.EtaleHomotopy.Site.SheafResolution

/-!
# The spectral sequence of a simplicial scheme

Friedlander, Proposition 2.4. For an abelian sheaf on the simplicial
étale site, the first page consists of the ordinary étale cohomology
of the levels. The spectral sequence converges to étale cohomology of
the simplicial scheme, via the finite filtration exhibited below.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

open CategoryTheory.Abelian CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

variable {X : SimplicialObject Scheme.{u}} (F : AbelianSheaf X)

/-- The resolution of the constant sheaf of integers by the augmented
simplex chains. -/
abbrev integerResolution (X : SimplicialObject Scheme.{u}) : ExactTower (AbelianSheaf X) :=
  SimplexResolution.sheafTower X (AddCommGrpCat.of (ULift.{u + 1} ℤ))

/-- The cohomological spectral sequence of the étale site of a simplicial scheme. -/
abbrev etaleSpectralSequence : CohomologicalSpectralSequence Ab.{u + 1} 1 :=
  (integerResolution X).extSpectralSequence F

/-- Identification of the first page with cohomology on the ordinary small étale sites. -/
def etaleFirstPage (p q : ℕ) :
    ((etaleSpectralSequence F).page 1).X (p, q) ≅
      (levelCohomology (X _⦋p⦌) q).obj ((restrictSheaf X (op ⦋p⦌) Ab.{u + 1}).obj F) :=
  ((extFunctor.{u + 1} q).mapIso
    (SimplexResolution.termIsoExtension X (AddCommGrpCat.of (ULift.{u + 1} ℤ)) p).symm.op).app F
    ≪≫ (extensionCohomologyEquiv (op ⦋p⦌) F q).toAddCommGrpIso

/-- Vanishing outside the first quadrant on every page. -/
theorem etaleSpectralSequence_isZero (r : ℤ) (hr : 1 ≤ r) (x : ℤ × ℤ)
    (hx : x.1 < 0 ∨ x.2 < 0) :
    IsZero (((etaleSpectralSequence F).page r hr).X x) :=
  ((integerResolution X).extCouple F).firstQuadrant.isZero r hr x hx

/-- The induced decreasing filtration on étale cohomology. -/
abbrev etaleFiltration (n p : ℕ) : AddSubgroup (F.H.{u + 1} n) :=
  (integerResolution X).extFiltration F n p

/-- Higher filtration terms are subgroups of the preceding ones. -/
theorem etaleFiltration_antitone (n : ℕ) : Antitone (etaleFiltration F n) :=
  (integerResolution X).extFiltration_antitone F n

/-- The first term of the filtration is the entire cohomology group. -/
theorem etaleFiltration_zero (n : ℕ) : etaleFiltration F n 0 = ⊤ :=
  (integerResolution X).extFiltration_zero F n

/-- There are at most `n + 1` nonzero graded quotients in total degree `n`. -/
theorem etaleFiltration_eq_bot (n p : ℕ) (hp : n < p) : etaleFiltration F n p = ⊥ :=
  (integerResolution X).extFiltration_eq_bot F n p hp

/-- The successive quotients of the filtration on the abutment. -/
abbrev etaleGraded (n p : ℕ) :=
  etaleFiltration F n p ⧸ (etaleFiltration F n (p + 1)).comap (etaleFiltration F n p).subtype

/-- Convergence of the spectral sequence, with explicit stabilization bounds. -/
def etaleConvergence (p q : ℕ) (r : ℤ) (hp : (p : ℤ) < r) (hq : (q : ℤ) + 1 < r) :
    AddCommGrpCat.of (etaleGraded F (p + q) p) ≅
      ((etaleSpectralSequence F).page r (by omega)).X (p, q) :=
  (integerResolution X).extConvergence F p q r hp hq

end

end EtaleHomotopy
