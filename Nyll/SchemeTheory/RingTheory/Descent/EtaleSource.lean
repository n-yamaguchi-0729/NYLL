/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import StacksFrontier.AlgebraicGeometry.Descent.MorphismProperty.FaithfullyFlatRing
import StacksFrontier.RingTheory.Etale.PushoutLift.Auxiliary

/-!
# Faithfully flat descent along an algebra tower

The ring-homomorphism descent theorems give the algebra forms of finite type
and finite presentation. Stacks also supplies étaleness descent.
-/

@[expose] public section

universe u v w

/-- The algebra form of Stacks Tag 0367 for a tower with a faithfully flat upper map. -/
theorem Algebra.FiniteType.of_faithfullyFlat_of_finitePresentation
    (R : Type u) (A : Type v) (B : Type w) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Module.FaithfullyFlat A B] [Algebra.FinitePresentation A B] [Algebra.FiniteType R B] :
    Algebra.FiniteType R A := by
  have hcomp : ((algebraMap A B).comp (algebraMap R A)).FiniteType := by
    rw [← IsScalarTower.algebraMap_eq R A B, RingHom.finiteType_algebraMap]
    infer_instance
  exact RingHom.finiteType_algebraMap.mp
    (RingHom.finiteType_of_comp_of_faithfullyFlat_of_finitePresentation hcomp
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
      (RingHom.finitePresentation_algebraMap.mpr inferInstance))

/-- The algebra form of Stacks Tag 02KK for a tower with a faithfully flat upper map. -/
theorem Algebra.FinitePresentation.of_faithfullyFlat_of_finitePresentation
    (R : Type u) (A : Type v) (B : Type w) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Module.FaithfullyFlat A B] [Algebra.FinitePresentation A B] [Algebra.FinitePresentation R B] :
    Algebra.FinitePresentation R A := by
  have hcomp : ((algebraMap A B).comp (algebraMap R A)).FinitePresentation := by
    rw [← IsScalarTower.algebraMap_eq R A B, RingHom.finitePresentation_algebraMap]
    infer_instance
  exact RingHom.finitePresentation_algebraMap.mp
    (RingHom.finitePresentation_of_comp_of_faithfullyFlat (algebraMap R A) (algebraMap A B)
      hcomp (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
      (RingHom.finitePresentation_algebraMap.mpr inferInstance))

namespace SchemeTheory

variable (R : Type u) (A : Type v) (B : Type w)
  [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

/-- Étaleness descends along a faithfully flat étale source cover. -/
theorem etale_of_faithfullyFlat_of_etale
    [Module.FaithfullyFlat A B] [Algebra.Etale A B] [Algebra.Etale R B] :
    Algebra.Etale R A := by
  have : Algebra.FinitePresentation R A :=
    Algebra.FinitePresentation.of_faithfullyFlat_of_finitePresentation R A B
  exact Stacks.Etale.PushoutLift.etale_of_faithfullyFlat_of_etale (U := B)

end SchemeTheory
