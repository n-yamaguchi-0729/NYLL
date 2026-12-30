/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Integral

public import Nyll.SchemeTheory.Normalization.FiniteSeparable
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Properties
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.NormalUnramifiedTFAE
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Finrank

/-! # Detecting finite étale normalization by stalks or fiber ranks -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace EtaleFundamentalGroups

universe u

/-- Original Tag 0BTF `(5) ⇒ (4)`: if the actual normalization becomes
unramified over every scheme local ring, it is globally finite étale.
The finite function-field extension need not be Galois or separable. -/
theorem finiteEtale_normalization_of_stalk_unramified
    (X : Scheme.{u}) [IsIntegral X] [IsNormalIntegral X]
    (L : Type u) [Field L] [Algebra X.functionField L]
    [FiniteDimensional X.functionField L]
    (hlocal : ∀ x : X,
      FormallyUnramified (pullback.snd
          (X.genericExtensionMorphism L).fromNormalization (X.fromSpecStalk x)) ∧
        LocallyOfFiniteType (pullback.snd
          (X.genericExtensionMorphism L).fromNormalization (X.fromSpecStalk x))) :
    IsFinite (X.genericExtensionMorphism L).fromNormalization ∧
      Etale (X.genericExtensionMorphism L).fromNormalization := by
  have : IsNormal X := IsNormalIntegral.isNormal X
  have criteria := normalization_unramified_tfae X L (X.genericExtensionMorphism L) rfl
  apply (criteria.out 4 3).mp
  intro x
  exact (unramified_iff_locallyOfFiniteType_and_formallyUnramified _).mpr
    ⟨(hlocal x).2, (hlocal x).1⟩

/-- The integral fiber morphisms are finite when étale. Over a residue
field their rank is determined at its only point, so Stacks 0BTF applies. -/
theorem finiteEtale_normalization_of_fiber_etale_degree
    (X : Scheme.{u}) [IsIntegral X] [IsNormalIntegral X]
    (L : Type u) [Field L] [Algebra X.functionField L]
    [FiniteDimensional X.functionField L]
    (hfiber : ∀ x : X,
      Etale ((X.genericExtensionMorphism L).fromNormalization.fiberToSpecResidueField x) ∧
        Module.finrank X.functionField L ≤
          ((X.genericExtensionMorphism L).fromNormalization.fiberToSpecResidueField x).finrank
            (IsLocalRing.closedPoint (X.residueField x))) :
    IsFinite (X.genericExtensionMorphism L).fromNormalization ∧
      Etale (X.genericExtensionMorphism L).fromNormalization := by
  have : IsNormal X := IsNormalIntegral.isNormal X
  have criteria := normalization_unramified_tfae X L (X.genericExtensionMorphism L) rfl
  apply (criteria.out 7 3).mp
  intro x
  let g := (X.genericExtensionMorphism L).fromNormalization.fiberToSpecResidueField x
  obtain ⟨het, lower⟩ := hfiber x
  have : IsIntegralHom g :=
    inferInstanceAs (IsIntegralHom (pullback.snd
      (X.genericExtensionMorphism L).fromNormalization (X.fromSpecResidueField x)))
  have : IsFinite g :=
    (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType g).mpr ⟨inferInstance, inferInstance⟩
  let d := g.finrank (IsLocalRing.closedPoint (X.residueField x))
  refine ⟨d, lower, ?_, het⟩
  apply (Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq g d).mpr
  intro y
  exact congrArg g.finrank (Subsingleton.elim y (IsLocalRing.closedPoint (X.residueField x)))

end EtaleFundamentalGroups
