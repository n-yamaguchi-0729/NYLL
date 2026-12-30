/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Symmetric.Invariants
public import Nyll.GaloisCohomology.HilbertianFields.Galois.Symmetric.Nonsolvable
public import Nyll.GaloisCohomology.HilbertianFields.Galois.Symmetric.Polynomial
public import Nyll.GaloisCohomology.HilbertianFields.Galois.Symmetric.Quotient
public import Nyll.GaloisCohomology.HilbertianFields.Galois.Symmetric.Realization
public import Nyll.GaloisCohomology.HilbertianFields.Galois.Symmetric.Stabilizer

/-!
# Symmetric groups over Hilbertian fields

The invariant ring of a finite permutation group acting on the variables
of a polynomial ring gives a Galois realization whenever those invariants
are polynomial. For the full symmetric group these files construct finite
Galois extensions and irreducible separable polynomials with the natural
action on their roots. They also give continuous symmetric quotients and
a nonsolvable finite quotient of the absolute Galois group.
-/
