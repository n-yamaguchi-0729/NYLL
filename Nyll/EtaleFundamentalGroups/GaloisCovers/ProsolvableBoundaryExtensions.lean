module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GaloisCovers.ProsolvableBoundary
public import Nyll.ProCGroups.FiniteGroups.StandardClasses
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualCore

/-!
# Prosolvable comparison from actual boundary-cover extensions

This file re-exports the public categorical endpoint from `ProsolvableBoundary`.
It does not assume injectivity, essential surjectivity, or the desired prosolvable
comparison.  Its input is an actual finite-etale extension object, together
with its pullback isomorphism, for every finite abelian Galois cover occurring
over an open-normal pullback component.
-/
