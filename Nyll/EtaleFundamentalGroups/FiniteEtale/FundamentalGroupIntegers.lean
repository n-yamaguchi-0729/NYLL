/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.FiniteEtale.Integers
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Connected
public import Nyll.EtaleFundamentalGroups.Pi1.FiniteEtale.GaloisCategory
public import Mathlib.CategoryTheory.Galois.Decomposition

/-!
# The étale fundamental group of the integers

Every connected finite étale cover of the integers has a singleton geometric fiber. Testing on
Galois objects shows that the fundamental group is trivial at every geometric point.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.FiniteEtale

namespace AlgebraicGeometry.FiniteEtale

/-- 任意の幾何点を基点として、
整数環のスペクトルの étale 基本群は自明である。 -/
theorem subsingleton_fundamentalGroup_specInt
    (Ω : Type) [Field Ω] [IsSepClosed Ω]
    (ξ : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of ℤ)) :
    Subsingleton π₁ᵉᵗ(ξ) := by
  constructor
  intro a b
  apply Aut.ext
  apply Iso.ext
  apply PreGaloisCategory.natTrans_ext_of_isGalois (fiber ξ)
  intro Y _
  let _ : ConnectedSpace Y.left := connectedSpace_left_of_isConnected Y
  let _ : Subsingleton ((fiber ξ).obj Y) :=
    subsingleton_fiber_of_connected_over_integers Ω ξ Y
  ext x
  exact Subsingleton.elim _ _

end AlgebraicGeometry.FiniteEtale
