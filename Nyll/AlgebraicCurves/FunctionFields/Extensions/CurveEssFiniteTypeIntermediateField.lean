/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendentalPerfectField
import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental

/-! # Curve fields inside a function field -/

public section

namespace AlgebraicCurve

open IntermediateField

/-- Finiteness above a coordinate descends through an arbitrary embedding, even
when the coordinate is algebraic over the ground field. -/
theorem finiteDimensional_of_embedded_coordinate {K E F : Type*} [Field K] [Field E] [Field F]
    [Algebra K E] [Algebra K F] (j : E →ₐ[K] F) (u : E)
    (hd : FiniteDimensional K⟮j u⟯ F) : FiniteDimensional K⟮u⟯ E := by
  let A := K⟮u⟯
  let B := A.map j
  have : FiniteDimensional B F := by
    unfold B A
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    exact hd
  let e := IntermediateField.equivMap A j
  let : Algebra A B := e.toRingEquiv.toRingHom.toAlgebra
  let : Algebra E F := j.toRingHom.toAlgebra
  let : Algebra A F := ((algebraMap E F).comp (algebraMap A E)).toAlgebra
  have : IsScalarTower A E F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A B F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite A B := Module.Finite.of_surjective (Algebra.linearMap A B) e.surjective
  have : Module.Finite A F := Module.Finite.trans B F
  exact Module.Finite.left A E F

/-- Descend the coordinate to any embedded field containing its preimage. The source
coordinate field surjects onto its image, so finiteness passes through the tower. -/
theorem curve_of_embedded_coordinate {K E F : Type*} [Field K] [Field E] [Field F]
    [Algebra K E] [Algebra K F] [PerfectField K]
    (j : E →ₐ[K] F) (u : E) (hu : Transcendental K (j u))
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F) :
    IsCurveOver K E ∧ Algebra.EssFiniteType K E ∧
      (∃ y : E, Transcendental K y ∧ FiniteDimensional K⟮y⟯ E) := by
  have hd := finiteDimensional_of_embedded_coordinate j u
    (finiteDimensional_adjoin_of_transcendental_of_exists hfg hu)
  have ht : Transcendental K u := fun (h : IsAlgebraic K u) =>
    hu (h.isIntegral.map j).isAlgebraic
  exact ⟨isCurveOver_of_transcendental_of_perfectField ht hd,
    essFiniteType_of_finiteDimensional_adjoin_simple (x := u) hd, u, ht, hd⟩

theorem isCurveOver_and_essFiniteType_intermediateField_of_transcendental_mem
    (K F : Type) [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
    (E : IntermediateField K F) (t : F) (htE : t ∈ E) (ht : Transcendental K t)
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set
      F)) F) :
    AlgebraicCurve.IsCurveOver K E ∧ Algebra.EssFiniteType K E ∧
      (∃ x : E, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set E))
        E) :=
  curve_of_embedded_coordinate E.val ⟨t, htE⟩ ht hfg

end AlgebraicCurve
