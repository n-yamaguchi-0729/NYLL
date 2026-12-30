module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianMultiplicationAlgebraicPoints
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianUnitMultiplicationAlgebraicPoints

/-!
# Field Galois displacement of actual algebraic division points

The coefficient-field action on an actual division point agrees with the
action on the geometric fibre. Consequently its displacement is the actual
multiplication-monodromy torsion point. No comparison of actions is assumed.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian.RelativeGroupLaw

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
  {A : Scheme} {f : A ⟶ Spec (.of K)} [IsProper f] [Smooth f]
  (G : RelativeGroupLaw K f) (hc : G.IsCommutative)
  {L : Type} [Field L] [Algebra K L]
  {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra L Ω]
  [IsScalarTower K L Ω] [IsSepClosed Ω]

omit [IsAlgClosed K] in
/-- Coefficient Galois action is the actual fibre action on the algebraic
point underlying a multiplication-cover fibre element. -/
theorem multiplicationFiberAlgPoint_field_smul
    (j : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K L))) f)
    (n : ℕ+) (σ : Ω ≃ₐ[L] Ω)
    (z : (FiniteEtale.fiber
      (Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫ j.val)).obj
        (G.multiplicationCover hc n)) :
    let ξ := AlgPoints.mapPoint (IsScalarTower.toAlgHom K L Ω) j
    let η := Spec.map (CommRingCat.ofHom (algebraMap L Ω))
    let g := FiniteEtale.fundamentalGroupHom j.val η
      (toAut (FiniteEtale.fiber η) (Ω ≃ₐ[L] Ω) σ)
    (σ.restrictScalars K) • G.multiplicationFiberAlgPoint hc ξ n z =
      G.multiplicationFiberAlgPoint hc ξ n (g • z) := by
  have hn : IsUnit ((n : ℕ) : K) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.ne_zero)
  exact UnitMultiplication.fiberAlgPoint_field_smul G hc j ⟨n, hn⟩ σ z

/-- The Galois displacement of an actual algebraic division point is the
base change of its actual multiplication-monodromy torsion point. -/
theorem multiplicationFiberAlgPoint_field_displacement
    (j : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K L))) f)
    (n : ℕ+)
    (τ : FiniteEtale.fiber
        (Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫ j.val) ≅
      FiniteEtale.fiber (G.one (𝟙 (Spec (.of K)))).val)
    (σ : Ω ≃ₐ[L] Ω)
    (z : (FiniteEtale.fiber
      (Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫ j.val)).obj
        (G.multiplicationCover hc n)) :
    let ξ := AlgPoints.mapPoint (IsScalarTower.toAlgHom K L Ω) j
    let η := Spec.map (CommRingCat.ofHom (algebraMap L Ω))
    let g := FiniteEtale.fundamentalGroupHom j.val η
      (toAut (FiniteEtale.fiber η) (Ω ≃ₐ[L] Ω) σ)
    (σ.restrictScalars K) • G.multiplicationFiberAlgPoint hc ξ n z -
        G.multiplicationFiberAlgPoint hc ξ n z =
      AlgPoints.map (Algebra.ofId K Ω)
        (G.multiplicationMonodromy hc n (continuousConjAut τ g)).val := by
  have hn : IsUnit ((n : ℕ) : K) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.ne_zero)
  exact UnitMultiplication.fiberAlgPoint_field_displacement G hc j ⟨n, hn⟩ τ σ z

end GoodReductionJacobian.RelativeGroupLaw
