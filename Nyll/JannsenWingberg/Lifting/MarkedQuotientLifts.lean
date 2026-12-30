/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.InverseLimits.Predicates
public import Nyll.JannsenWingberg.Lifting.FiniteMarkedLifts
public import Nyll.JannsenWingberg.Lifting.MarkedFiniteQuotientCompactness

/-! # Finite marked epimorphisms for a pro-p kernel -/

public section

namespace JannsenWingberg

open ProCGroups ProCGroups.ProC ContinuousCohomology
open ProCGroups.ProC.OpenNormalSubgroup
  (quotientProj quotientProj_eq_one_iff quotientProj_surjective)

universe u v

/-- The induced marking on any finite quotient has a `p`-group kernel when the original
marking has a pro-`p` kernel. -/
theorem isPGroup_quotientMarking_ker {G : Type u} {T : Type v}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group T] [TopologicalSpace T] [T2Space T]
    (p : ℕ) [Fact p.Prime] (πG : G →ₜ* T) (hπG : Function.Surjective πG)
    (hP : HasPGroupOpenNormalBasis p πG.toMonoidHom.ker) (U : OpenNormalSubgroup G) :
    IsPGroup p (quotientMarking πG hπG U).toMonoidHom.ker := by
  let q : πG.toMonoidHom.ker →ₜ* G ⧸ (U : Subgroup G) :=
    (quotientProj U).comp ⟨πG.toMonoidHom.ker.subtype, continuous_subtypeVal⟩
  have hRange : q.toMonoidHom.range = (quotientMarking πG hπG U).toMonoidHom.ker := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      change quotientProj (markedImage πG hπG U) (πG x.val) = 1
      rw [show πG x.val = 1 from MonoidHom.mem_ker.mp x.property, map_one]
    · intro hz
      obtain ⟨x, hx⟩ := quotientProj_surjective U z
      have hmark : quotientProj (markedImage πG hπG U) (πG x) = 1 :=
        (congrArg (quotientMarking πG hπG U) hx).trans (MonoidHom.mem_ker.mp hz)
      obtain ⟨y, hy, hπy⟩ := quotientProj_eq_one_iff.mp hmark
      have hker : x * y⁻¹ ∈ πG.toMonoidHom.ker := MonoidHom.mem_ker.mpr (by
        change πG (x * y⁻¹) = 1
        rw [map_mul, map_inv, show πG y = πG x from hπy, mul_inv_cancel])
      refine ⟨⟨x * y⁻¹, hker⟩, ?_⟩
      change quotientProj U (x * y⁻¹) = z
      rw [map_mul, map_inv, quotientProj_eq_one_iff.mpr hy, inv_one, mul_one, hx]
  let V := OpenNormalSubgroup.ker q
  have hV := hP.quotient_mem (FiniteGroupClass.pGroup_formation p) V
  rw [← hRange]
  exact hV.2.of_equiv (QuotientGroup.quotientKerEquivRange q.toMonoidHom)

/-- Finiteness of crossed homomorphisms with elementary abelian coefficients provides
finiteness of the epimorphisms at every finite stage of the marked compactness argument. -/
theorem finite_markedEpimorphism_of_finite_crossedHom {A G T : Type u}
    [Group A] [TopologicalSpace A]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group T] [TopologicalSpace T] [T2Space T]
    (p : ℕ) [Fact p.Prime]
    (hCrossed : ∀ (C : TopRep.{u} ℤ A) [Finite C] [DiscreteTopology C],
      Continuous (fun ga : A × C => C.ρ ga.1 ga.2) → (∀ c : C, p • c = 0) →
      Finite (CrossedHom C))
    (πA : A →ₜ* T) (πG : G →ₜ* T) (hπG : Function.Surjective πG)
    (hP : HasPGroupOpenNormalBasis p πG.toMonoidHom.ker) (U : OpenNormalSubgroup G) :
    Finite (MarkedEpimorphism πA πG hπG U) := by
  let f := quotientMarking πG hπG U
  let marking := (quotientProj (markedImage πG hπG U)).comp πA
  have : Finite (MarkedLift f marking) :=
    finite_markedLift_of_finite_crossedHom p hCrossed f marking
      (isPGroup_quotientMarking_ker p πG hπG hP U)
  let forget (e : MarkedEpimorphism πA πG hπG U) : MarkedLift f marking :=
    ⟨e.val, ContinuousMonoidHom.ext e.property.2⟩
  refine Finite.of_injective forget (fun _ _ h => Subtype.ext ?_)
  exact congrArg (fun lift : MarkedLift f marking => lift.val) h

end JannsenWingberg
