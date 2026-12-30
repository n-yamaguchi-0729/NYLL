/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Pointed simplicial sets

A vertex is a map from the standard zero-simplex. Morphisms in
the under category preserve this vertex.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

universe u

namespace EtaleHomotopy

/-- Simplicial sets under the standard vertex. -/
abbrev PointedSSet := Under (SSet.stdSimplex.{u}.obj ⦋0⦌)

end EtaleHomotopy
