/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Imperfect.AlgebraicDescent
public import Nyll.GaloisCohomology.HilbertianFields.Imperfect.CoefficientDescent
public import Nyll.GaloisCohomology.HilbertianFields.Imperfect.Criterion
public import Nyll.GaloisCohomology.HilbertianFields.Imperfect.Frobenius
public import Nyll.GaloisCohomology.HilbertianFields.Imperfect.GermPowers
public import Nyll.GaloisCohomology.HilbertianFields.Imperfect.HilbertPoint
public import Nyll.GaloisCohomology.HilbertianFields.Imperfect.LinearSubstitution
public import Nyll.GaloisCohomology.HilbertianFields.Imperfect.RelativeClosure
public import Nyll.GaloisCohomology.HilbertianFields.Imperfect.Uchida

/-!
# Hilbert irreducibility over imperfect fields

Uchida's theorem gives simultaneous irreducibility for finite families
including inseparable equations. The parameter substitution works at
the level of the Hilbert filter. The converse uses the obstruction
provided by a Frobenius equation over a perfect field.
-/
