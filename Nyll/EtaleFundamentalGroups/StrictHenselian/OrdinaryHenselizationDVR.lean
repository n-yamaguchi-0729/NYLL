/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.OrdinaryHenselization
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkNormalDomain
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkNoetherian
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-! # The ordinary henselization of a DVR is a DVR -/

@[expose] public section

noncomputable section

open IsLocalRing

namespace EtaleFundamentalGroups.StrictHenselian

universe u

/-- The ordinary henselization of a normal local domain is a domain. -/
instance ordinaryHenselization_isDomain (A : Type u)
    [CommRing A] [IsLocalRing A] [IsDomain A] [IsIntegrallyClosed A] :
    IsDomain (ordinaryHenselization A) :=
  geometricStalk_isDomain_of_normal (residue A)

variable (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]

/-- The original uniformizer generates the maximal ideal of the ordinary
henselization at the residue-field point. -/
theorem ordinaryHenselization_maximalIdeal_eq_span_uniformizer
    (π : A) (hπ : Irreducible π) :
    maximalIdeal (ordinaryHenselization A) = Ideal.span {ordinaryHenselizationMap A π} := by
  have hmax : (maximalIdeal A).map (ordinaryHenselizationMap A) =
      maximalIdeal (ordinaryHenselization A) :=
    geometricStalkStructureMap_map_maximalIdeal (residue A)
  rw [← hmax, hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]

/-- The native ordinary henselization of a DVR is a DVR with the original
uniformizer. -/
instance ordinaryHenselization_isDiscreteValuationRing :
    IsDiscreteValuationRing (ordinaryHenselization A) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hmax := ordinaryHenselization_maximalIdeal_eq_span_uniformizer A π hπ
  have hinj : Function.Injective (ordinaryHenselizationMap A) :=
    geometricStalkStructureMap_injective (residue A)
  have hπne : ordinaryHenselizationMap A π ≠ 0 := fun h =>
    hπ.ne_zero (hinj (h.trans (map_zero _).symm))
  have hfield : ¬ IsField (ordinaryHenselization A) := by
    rw [isField_iff_maximalIdeal_eq, hmax, Ideal.span_singleton_eq_bot]
    exact hπne
  have : IsNoetherianRing (ordinaryHenselization A) :=
    geometricStalk_isNoetherianRing (residue A)
  have hprincipal : (maximalIdeal (ordinaryHenselization A)).IsPrincipal :=
    ⟨⟨ordinaryHenselizationMap A π, hmax⟩⟩
  exact ((IsDiscreteValuationRing.TFAE (ordinaryHenselization A) hfield).out 5 1).mp hprincipal

end EtaleFundamentalGroups.StrictHenselian
