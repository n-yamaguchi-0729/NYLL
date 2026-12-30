module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Curve Model exists eq app Top of is Unit
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Models.Proofs.CurveModel_exists_eq_appTop_of_isUnit

universe u

open CategoryTheory AlgebraicGeometry AlgebraicCurve

theorem _root_.AlgebraicCurve.CurveModel.exists_eq_appTop_of_isUnit
    (k : Type u) [Field k] [IsAlgClosed k] (M : CurveModel k (RatFunc k))
    (u : Γ(M.C, ⊤)) :
    (hu : IsUnit u) →
    ∃ c : k, u = M.toBase.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) := by
  intro _
  have : IsIntegral M.C := M.isIntegral
  have : IsProper M.toBase := M.isProper
  let scalar : k →+* Γ(M.C, ⊤) := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ M.toBase.appTop).hom
  let : Algebra k Γ(M.C, ⊤) := scalar.toAlgebra
  let : Field Γ(M.C, ⊤) := (AlgebraicGeometry.isField_of_universallyClosed k M.toBase).toField
  have hfinite : scalar.Finite :=
    (AlgebraicGeometry.finite_appTop_of_universallyClosed k M.toBase).comp
      (RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2)
  have : Module.Finite k Γ(M.C, ⊤) := hfinite
  have : Algebra.IsIntegral k Γ(M.C, ⊤) := Algebra.IsIntegral.of_finite k Γ(M.C, ⊤)
  obtain ⟨a, ha⟩ :=
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := Γ(M.C, ⊤))).surjective u
  exact ⟨a, ha.symm⟩
end AlgebraicCurves.Models.Proofs.CurveModel_exists_eq_appTop_of_isUnit
end ProofImplementation
