/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Bisimplicial.RowComparison
public import Nyll.EtaleHomotopy.Site.ExtConvergence

/-!
# The row spectral sequence

Friedlander, Proposition 2.6. The first page is the cohomology
of the simplicial rows. The target is the cohomology of the
bisimplicial étale site, with a finite decreasing filtration.
The construction, first page and convergence are natural in the sheaf.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Bisimplicial

variable (X : Index ⥤ Scheme.{u})

/-- The spectral sequence arising from the horizontal resolution. -/
abbrev spectralSequenceFunctor :
    AbelianSheaf X ⥤ CohomologicalSpectralSequence Ab.{u + 1} 1 :=
  (horizontalResolution X).extSpectralSequenceFunctor

/-- A term of the spectral sequence, functorially in the coefficients. -/
abbrev term (r : ℤ) (hr : 1 ≤ r) (x : ℤ × ℤ) : AbelianSheaf X ⥤ Ab.{u + 1} :=
  (horizontalResolution X).termFunctor r hr x

/-- The first page consists of the cohomology of the rows. -/
def firstPage (p q : ℕ) :
    term X 1 (by omega) (p, q) ≅ rowRestriction X p ⋙ cohomology (row (op ⦋p⦌) ⋙ X) q :=
  rowCohomologyIso X p q

/-- The graded quotients of the induced filtration on cohomology. -/
abbrev graded (n p : ℕ) : AbelianSheaf X ⥤ Ab.{u + 1} :=
  (horizontalResolution X).extGradedFunctor n p

/-- The term in bidegree `(p,q)` at and beyond the stated bound computes
the `p`-th graded quotient in degree `p+q`. -/
def convergence (p q : ℕ) (r : ℤ) (hp : (p : ℤ) < r) (hq : (q : ℤ) + 1 < r) :
    graded X (p + q) p ≅ term X r (by omega) (p, q) :=
  (horizontalResolution X).extConvergenceNatIso p q r hp hq

variable {X} (F : AbelianSheaf X)

/-- All pages are supported in the first quadrant. -/
theorem firstQuadrant (r : ℤ) (hr : 1 ≤ r) (x : ℤ × ℤ) (hx : x.1 < 0 ∨ x.2 < 0) :
    IsZero ((((spectralSequenceFunctor X).obj F).page r hr).X x) :=
  ((horizontalResolution X).extCouple F).firstQuadrant.isZero r hr x hx

/-- The abutment filtration on the cohomology of the bisimplicial scheme. -/
abbrev filtration (n p : ℕ) : AddSubgroup (F.H.{u + 1} n) :=
  (horizontalResolution X).extFiltration F n p

theorem filtration_antitone (n : ℕ) : Antitone (filtration F n) :=
  (horizontalResolution X).extFiltration_antitone F n

theorem filtration_zero (n : ℕ) : filtration F n 0 = ⊤ :=
  (horizontalResolution X).extFiltration_zero F n

theorem filtration_eq_bot (n p : ℕ) (hp : n < p) : filtration F n p = ⊥ :=
  (horizontalResolution X).extFiltration_eq_bot F n p hp

/-- The `p`-th graded quotient is taken with respect to the actual cohomology filtration. -/
theorem graded_obj (n p : ℕ) :
    (graded X n p).obj F = AddCommGrpCat.of
      (filtration F n p ⧸ (filtration F n (p + 1)).comap (filtration F n p).subtype) := rfl

variable {F}

/-- A change of coefficients preserves the abutment filtration. -/
theorem filtration_map {G : AbelianSheaf X} (f : F ⟶ G) (n p : ℕ)
    {x : F.H.{u + 1} n} (hx : x ∈ filtration F n p) :
    Sheaf.H.map f n x ∈ filtration G n p :=
  (horizontalResolution X).extFiltration_map f n p hx

end EtaleHomotopy.Bisimplicial
