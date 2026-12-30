/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.KummerSpecialization
public import Nyll.EtaleCohomology.Classical.InvertiblePullback
public import Nyll.EtaleCohomology.Lefschetz.Components
import Nyll.EtaleCohomology.Classical.ExternalCupPullbackComposition

/-!
# Lefschetz operators on fibres of a polarized model

The class of the model restricts to the original field-valued Chern
class up to a single nonzero scalar, even for a disconnected smooth
proper fibre. We check the comparison on each component.
Transport of the operator requires only compatibility with cupping
by the single class of the model.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Scheme.Modules TopologicalSpace
open EtaleCohomology.Classical

namespace EtaleCohomology.Lefschetz

variable {X Y V : Scheme.{u}} {ℓ : ℕ} [Fact ℓ.Prime]

-- Carry out the induction before specializing the two graded modules.
private theorem bijective_iterateTwo_iff {F : Type*} [Field F]
    (H G : ℕ → ModuleCat.{u} F) (L : ∀ i, H i →ₗ[F] H (i + 2))
    (M : ∀ i, G i →ₗ[F] G (i + 2)) (q : ∀ a, H a ≃ₗ[F] G a)
    (hq : ∀ (a : ℕ) (x : H a), q (a + 2) (L a x) = M a (q a x)) (a i : ℕ) :
    Function.Bijective (iterateTwo H L a i) ↔ Function.Bijective (iterateTwo G M a i) := by
  have h (j : ℕ) (x : H a) :
      q (a + 2 * j) (iterateTwo H L a j x) = iterateTwo G M a j (q a x) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      exact (hq (a + 2 * j) (iterateTwo H L a j x)).trans (congrArg (M (a + 2 * j)) ih)
  have he : q (a + 2 * i) ∘ iterateTwo H L a i =
      iterateTwo G M a i ∘ q a := funext (h i)
  rw [← Function.Bijective.of_comp_iff' (q (a + 2 * i)).bijective, he]
  exact Function.Bijective.of_comp_iff _ (q a).bijective

/-- Isomorphisms in all degrees intertwining right multiplication by
two classes identify their Lefschetz assertions. -/
theorem bijective_lefschetzMap_iff_of_intertwining
    (η : rationalEllAdicCohomology ℓ X 2) (ξ : rationalEllAdicCohomology ℓ Y 2)
    (q : ∀ a, rationalEllAdicCohomology ℓ X a ≃ₗ[ℚ_[ℓ]] rationalEllAdicCohomology ℓ Y a)
    (hq : ∀ (a : ℕ) (x : rationalEllAdicCohomology ℓ X a),
      q (a + 2) (rationalEllAdicCup X ℓ a 2 (a + 2) rfl x η) =
        rationalEllAdicCup Y ℓ a 2 (a + 2) rfl (q a x) ξ)
    (n i : ℕ) (hi : i ≤ n) :
    Function.Bijective (lefschetzMap η n i hi) ↔ Function.Bijective (lefschetzMap ξ n i hi) := by
  rw [bijective_lefschetzMap_iff, bijective_lefschetzMap_iff]
  exact bijective_iterateTwo_iff (rationalEllAdicCohomology ℓ X) (rationalEllAdicCohomology ℓ Y)
    (fun b => (rationalEllAdicCup X ℓ b 2 (b + 2) rfl).flip η)
    (fun b => (rationalEllAdicCup Y ℓ b 2 (b + 2) rfl).flip ξ) q hq (n - i) i

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [IsAlgClosed K]
  [IsIntegral V] (v : V ⟶ Spec (.of R)) (d : EllPowerCoordinates R ℓ)
  (hR : IsUnit (ℓ : R)) {M : V.Modules} (hM : IsInvertible M)

/-- The class of the line bundle on the total space in a fixed system
of compatible coordinates over the coefficient ring. -/
def modelCycleClass : rationalEllAdicCohomology ℓ V 2 :=
  KummerCoordinates.rationalBoundary v d hR (invertibleModuleMultiplicativeGroupH1 hM)

variable (e : X ⟶ V) (p : X ⟶ Spec (.of K)) [IsProper p] [Smooth p]
  (φ : R →+* K) (h : e ≫ v = p ≫ Spec.map (CommRingCat.ofHom φ)) (hK : IsUnit (ℓ : K))

-- Only component inclusions are needed here. Keeping the test scheme
-- abstract in the caller avoids expanding a pullback of a component twice.
private theorem eq_smul_smoothClass_of_integral_pullback
    {L : X.Modules} (hL : IsInvertible L) (z : rationalEllAdicCohomology ℓ X 2) (a : ℚ_[ℓ])
    (hz : ∀ {T : Scheme.{u}} [IsIntegral T] (j : T ⟶ X),
      rationalEllAdicCohomologyPullback ℓ j 2 z =
        a • rationalInvertibleModuleCycleClass (j ≫ p) ℓ hK (hL.pullback j)) :
    z = a • rationalSmoothCycleClass p hK hL := by
  have : IsNoetherian X := noetherian_of_proper_over_field p
  let hd := fun x => (Smooth.isDomain_and_isIntegrallyClosed_stalk_of_field p x).1
  apply (bijective_component_restriction (ℓ := ℓ) hd 2).1
  funext Z
  let j := X.reducedIrreducibleComponentι Z.val Z.property
  change rationalEllAdicCohomologyPullback ℓ j 2 z =
    rationalEllAdicCohomologyPullback ℓ j 2 (a • rationalSmoothCycleClass p hK hL)
  rw [LinearMap.map_smul]
  exact (hz j).trans (congrArg (a • ·) (rationalSmoothCycleClass_component p hK hL Z).symm)

include h

/-- Pullback to an arbitrary smooth proper geometric fibre gives the
usual smooth Chern class, multiplied by one nonzero scalar. This also
covers disconnected and empty fibres. -/
theorem modelCycleClass_pullback :
    ∃ a : ℚ_[ℓ], a ≠ 0 ∧
      rationalEllAdicCohomologyPullback ℓ e 2 (modelCycleClass v d hR hM) =
        a • rationalSmoothCycleClass p hK (hM.pullback e) := by
  obtain ⟨a, ha, he⟩ := KummerCoordinates.exists_specialization_scalar v φ d hR hK
  refine ⟨a, ha, ?_⟩
  apply eq_smul_smoothClass_of_integral_pullback p hK (hM.pullback e)
  intro T _ j
  refine (LinearMap.congr_fun (rationalEllAdicCohomologyPullback_comp j e ℓ 2)
    (modelCycleClass v d hR hM)).symm.trans ?_
  have w : (j ≫ e) ≫ v = (j ≫ p) ≫ Spec.map (CommRingCat.ofHom φ) := by
    rw [Category.assoc, h, Category.assoc]
  have hz := he (j ≫ e) (j ≫ p) w (invertibleModuleMultiplicativeGroupH1 hM)
  rw [invertibleModuleMultiplicativeGroupH1_pullback] at hz
  refine hz.trans (congrArg (a • ·) ?_)
  exact rationalInvertibleModuleCycleClass_iso (j ≫ p) ℓ hK (hM.pullback (j ≫ e))
    ((hM.pullback e).pullback j) ((pullbackComp j e).symm.app M)

/-- The comparison scalar can be removed from the Lefschetz assertion. -/
theorem bijective_lefschetzMap_modelCycleClass_iff (n i : ℕ) (hi : i ≤ n) :
    Function.Bijective (lefschetzMap
      (rationalEllAdicCohomologyPullback ℓ e 2 (modelCycleClass v d hR hM)) n i hi) ↔
    Function.Bijective (lefschetzMap (rationalSmoothCycleClass p hK (hM.pullback e)) n i hi) := by
  obtain ⟨a, ha, he⟩ := modelCycleClass_pullback v d hR hM e p φ h hK
  rw [he, bijective_lefschetzMap_iff, bijective_lefschetzMap_iff]
  exact bijective_cupPower_smul_iff _ _ _ a ha

end EtaleCohomology.Lefschetz
