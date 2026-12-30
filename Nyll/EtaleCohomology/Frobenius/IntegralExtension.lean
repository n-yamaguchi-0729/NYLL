/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafBlockWeights
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafRestrictionIsogeny
import Mathlib.Tactic.Group

/-!
# Choosing the lattice of an extension

The integral models of the subrepresentation and quotient are left
unchanged. The block lattice in the middle has the required reduction
sequence at every level and is isogenous to the original model.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.ConstantSheaf Stacks.GroupCohomology Stacks.EtaleCohomology
open scoped Stacks.DiscreteModuleTopology Matrix

namespace EtaleCohomology

attribute [local instance] discreteForget₂AddCommGrpCat
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable {ℓ : ℕ} [Fact ℓ.Prime] (B : BigEtaleSite.{u}) (X : B.Scheme)
    [ConnectedSpace X.obj] [IsNoetherian X.obj] (x : GeometricPoint X.obj)
    {r : ℕ} {T : EtaleFundamentalGroup X.obj x →* GL (Fin r) ℚ_[ℓ]} (hT : Continuous T)

/-- A second integral realization of the same rational representation
computes the same rational cohomology by way of an isogeny. -/
theorem exists_isogeny_of_integral_conjugate
    {T' : EtaleFundamentalGroup X.obj x →* GL (Fin r) ℤ_[ℓ]} (ht : Continuous T')
    (P : GL (Fin r) ℚ_[ℓ])
    (hP : ∀ g, (T' g).val.map (PadicInt.Coe.ringHom (p := ℓ)) = (P⁻¹ * T g * P).val) :
    let A := LAdicSheaf.representationSheaf B X x T hT
    let M := representationLAdicSheaf B X x
      (canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x) T' ht
    ∃ (u : A ⟶ M) (v : M ⟶ A) (N : ℕ),
      u ≫ v = (ℓ ^ N) • 𝟙 A ∧ v ≫ u = (ℓ ^ N) • 𝟙 M := by
  have := compactSpace_etaleFundamentalGroup X.obj x
  let W := (exists_conj_integral T hT).choose
  let R := W⁻¹ * P
  refine exists_representationLAdicSheaf_isogeny_of_conj B X x
    (canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x)
    (continuous_integralModel T hT) ht R ?_
  intro g
  have ha : (integralModel T hT g).val.map (PadicInt.Coe.ringHom (p := ℓ)) =
      (W⁻¹ * T g * W).val := congrArg Units.val (map_integralModel T hT g)
  have he : P⁻¹ * T g * P = R⁻¹ * (W⁻¹ * T g * W) * R := by
    unfold R
    group
  change (T' g).val.map _ = R⁻¹.val * (integralModel T hT g).val.map _ * R.val
  rw [ha, hP, he]
  rfl

variable {a c : ℕ}
    {J : Matrix (Fin r) (Fin a) ℤ_[ℓ]} {J' : Matrix (Fin a) (Fin r) ℤ_[ℓ]}
    {K : Matrix (Fin c) (Fin r) ℤ_[ℓ]} {K' : Matrix (Fin r) (Fin c) ℤ_[ℓ]}
    (hs : IsSplitting J J' K K')
    {α : EtaleFundamentalGroup X.obj x →* GL (Fin a) ℚ_[ℓ]} (hα : Continuous α)
    {γ : EtaleFundamentalGroup X.obj x →* GL (Fin c) ℚ_[ℓ]} (hγ : Continuous γ)
    (hJ : ∀ g, (T g).val * J.map (PadicInt.Coe.ringHom (p := ℓ)) =
      J.map (PadicInt.Coe.ringHom (p := ℓ)) * (α g).val)
    (hK : ∀ g, K.map (PadicInt.Coe.ringHom (p := ℓ)) * (T g).val =
      (γ g).val * K.map (PadicInt.Coe.ringHom (p := ℓ)))

include hs hJ hK in
/-- A short exact sequence on the two coordinate blocks gives a
levelwise short exact sequence after replacing the middle lattice. -/
theorem exists_shortExact_of_blocks :
    let A := LAdicSheaf.representationSheaf B X x α hα
    let V := LAdicSheaf.representationSheaf B X x T hT
    let C := LAdicSheaf.representationSheaf B X x γ hγ
    ∃ (M : LAdicSheaf.{u, u + 1} B X ℓ) (a : A ⟶ M) (b : M ⟶ C)
      (hw : ∀ n, LAdicSheaf.padicLevelMap a n ≫ LAdicSheaf.padicLevelMap b n = 0),
      (∀ n, (ShortComplex.mk _ _ (hw n)).ShortExact) ∧
        ∃ (u : V ⟶ M) (v : M ⟶ V) (N : ℕ),
          u ≫ v = (ℓ ^ N) • 𝟙 V ∧ v ≫ u = (ℓ ^ N) • 𝟙 M := by
  have := compactSpace_etaleFundamentalGroup X.obj x
  obtain ⟨P, T', ht, hP, hin, hout⟩ := hs.exists_integral_conj T hT α hα γ hγ hJ hK
  let E := canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x
  have hu (g) : J * (integralModel α hα g).val = (T' g).val * J := (hin g).symm
  let u := representationLAdicSheafMap B X x E (continuous_integralModel α hα) ht J hu
  let v := representationLAdicSheafMap B X x E ht (continuous_integralModel γ hγ) K hout
  have hw (n) : LAdicSheaf.padicLevelMap u n ≫ LAdicSheaf.padicLevelMap v n = 0 := by
    rw [← LAdicSheaf.padicLevelMap_comp, ← representationLAdicSheafMap_mul,
      representationLAdicSheafMap_eq_of_eq B X x E _ _ _
        (fun g => by rw [Matrix.zero_mul, Matrix.mul_zero]) hs.comp_zero,
      representationLAdicSheafMap_zero, LAdicSheaf.padicLevelMap_zero]
  refine ⟨_, u, v, hw, fun n => ?_, exists_isogeny_of_integral_conjugate B X x hT ht P hP⟩
  exact shortExact_padicLevelMap_representationLAdicSheafMap B X x
    (continuous_integralModel α hα) ht (continuous_integralModel γ hγ) J hu K hout
    (fun m => (hs.map (PadicInt.toZModPow m)).mulVec_injective)
    (fun m => (hs.map (PadicInt.toZModPow m)).mulVec_surjective)
    (fun m => (hs.map (PadicInt.toZModPow m)).exact) n (hw n)

end EtaleCohomology
