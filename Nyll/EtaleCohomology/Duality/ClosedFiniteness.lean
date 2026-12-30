/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.AdicFiniteness
import Nyll.EtaleCohomology.Classical.AdicProjection
import Nyll.EtaleCohomology.Classical.ConstantModuleComparison
import Nyll.EtaleFundamentalGroups.Cohomology.H1FiniteCover
import Nyll.EtaleCohomology.Duality.CompactFiniteness
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.PoincareDualityInduction
import StacksFrontier.CategoryTheory.Abelian.ExtAdjunction

/-!
# Finiteness for a possibly singular proper boundary

The identity compactification has extension by zero isomorphic to the
identity. This gives ordinary finiteness directly from compact support
without applying smooth duality to the boundary.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open Stacks.ExtAdjunction Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor
open EtaleCohomology.Classical

namespace EtaleCohomology.Duality

variable {k : Type u} [Field k] [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProper p]

include p

private theorem finite_ext_of_proper (i : ℕ) :
    Finite (Ext.{u + 1} (unitSheaf (X := X) ℓ) (unitSheaf ℓ) i) := by
  have : CompactSpace X := ⟨by
    simpa using QuasiCompact.isCompact_preimage (f := p) Set.univ isOpen_univ isCompact_univ⟩
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsNoetherian X := ⟨⟩
  let O := unitSheaf (X := X) ℓ
  let e := unitSheafIsoExtensionByZeroId ℓ X
  have : Finite (Ext.{u + 1} O
      ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) (𝟙 X)).obj O) i) :=
    finite_compactSupport_mod ℓ p (CompactificationOf.ofProper p) i
  exact Finite.of_injective _ (postcomp_mk₀_bijective_of_isIso.{u + 1} (X := O) e.hom i).injective

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

/-- Ordinary cohomology of a proper scheme is finite with cyclic coefficients,
including for singular and disconnected closed complements. -/
theorem finite_finiteLevelCohomology_of_proper (r i : ℕ) :
    Finite (finiteLevelCohomology X ℓ r i) := by
  have hf := finite_ext_of_proper ℓ p i
  let A (N : ℕ) := Finite (Sheaf.H.{u}
    ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} (ZMod N)))) i)
  have he := constantModuleExtAddEquiv (ZMod ℓ) X i
  have hN : A ℓ := Finite.of_equiv _ he.toEquiv
  exact finite_finiteLevelCohomology_of_mod X ℓ i ((congrArg A (pow_one ℓ)).mpr hN) r

/-- Finite dimensionality on the singular proper boundary as well
as on the proper ambient scheme. -/
theorem finiteDimensional_rationalEllAdicCohomology_of_proper (i : ℕ) :
    FiniteDimensional ℚ_[ℓ] (rationalEllAdicCohomology ℓ X i) :=
  finiteDimensional_rationalEllAdicCohomology_of_mod X ℓ i
    (finite_finiteLevelCohomology_of_proper ℓ p 0 i)

end EtaleCohomology.Duality
