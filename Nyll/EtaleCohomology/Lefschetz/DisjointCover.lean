/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.AdicPullback
import Nyll.EtaleCohomology.Classical.EtaleRestrictionCohomologyComparison
import Nyll.EtaleCohomology.Classical.FiniteSigmaCohomology
import Nyll.EtaleCohomology.Lefschetz.JointPullback
import Mathlib.RingTheory.Flat.Localization

/-!
# Detection on a finite disjoint cover

The pullbacks to a finite open partition detect cohomology with finite
coefficients, by the terminal object of the small étale site. Passing to
the inverse limit and then inverting the prime retains this property.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits EtaleCohomology.Classical
open scoped nonZeroDivisors

namespace EtaleCohomology.Lefschetz

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

variable {X : Scheme.{u}} {ι : Type u} {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ X)
    [∀ i, IsOpenImmersion (f i)]
    (hc : ∀ x : X, ∃ i, x ∈ Set.range (f i).base)
    (hd : ∀ i j : ι, i ≠ j → Disjoint (Set.range (f i).base) (Set.range (f j).base))

include hc hd in
private theorem isIso_disjoint_cover : IsIso (Sigma.desc f) := by
  have : IsOpenImmersion (Sigma.desc f) :=
    isOpenImmersion_sigmaDesc _ f (fun i j hij => hd i j hij)
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨i, y, rfl⟩ := hc x
  exact ⟨Sigma.ι Y i y, congrArg (fun a : Y i ⟶ X => a y) (Sigma.ι_comp_desc f i)⟩

variable [Finite ι]

-- The cohomological argument only needs the coproduct to represent X.
-- Work with arbitrary objects of the étale site until the finite-level step.
private theorem sheaf_ext_of_sigma_iso (U : ι → X.Etale)
    (hs : IsIso (etaleSigma U).hom)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (m : ℕ) (a b : Sheaf.H.{u} F m)
    (h : ∀ i, etaleAbelianCohomologyPullbackMap (U i).hom F m a =
      etaleAbelianCohomologyPullbackMap (U i).hom F m b) : a = b := by
  let : Fintype ι := Fintype.ofFinite ι
  have : MorphismProperty.ContainsIdentities (@Etale : MorphismProperty Scheme.{u}) :=
    ⟨fun _ => inferInstance⟩
  let t : IsTerminal (Scheme.Etale.mk (𝟙 X)) := MorphismProperty.Over.mkIdTerminal _ _
  let e : etaleSigma U ≅ Scheme.Etale.mk (𝟙 X) :=
    MorphismProperty.Over.isoMk (asIso (etaleSigma U).hom) (Category.comp_id _)
  let hT := t.ofIso e.symm
  apply (sheafCohomologyTerminalEquiv X.smallEtaleTopology hT F m).injective
  apply (etaleFiniteSigmaCohomologyEquiv U F m).injective
  funext i
  apply (etaleCohomologyPresheafRestrictionEquiv (U i) F m).injective
  have ht := etaleCohomologyPresheafRestrictionEquiv_terminal_restriction
    (U i) hT (etaleSigmaInj U i) F m
  refine (ht a).trans (Eq.trans ?_ (ht b).symm)
  exact congrArg (Sheaf.H.map ((etaleAbelianPullbackRestrictionIso (U i).hom).hom.app F) m) (h i)

private theorem injective_cohomology_iso (V : Scheme.{u})
    {F G : Sheaf V.smallEtaleTopology AddCommGrpCat.{u}} (e : F ≅ G) (m : ℕ) :
    Function.Injective (Sheaf.H.map e.hom m) := by
  have hl : Function.LeftInverse (Sheaf.H.map e.inv m) (Sheaf.H.map e.hom m) := by
    intro x
    exact (Sheaf.H.map_comp_apply e.hom e.inv x).symm.trans
      ((congrArg (fun t : F ⟶ F => Sheaf.H.map t m x) e.hom_inv_id).trans
        (Sheaf.H.map_id_apply x))
  exact hl.injective

variable (ℓ : ℕ) [Fact ℓ.Prime]

include hc hd in
/-- Pullbacks to the summands detect equality at every finite level. -/
theorem finiteLevel_ext_of_disjoint_cover (n m : ℕ) (a b : finiteLevelCohomology X ℓ n m)
    (h : ∀ i, finiteLevelCohomologyPullback ℓ (f i) n m a =
      finiteLevelCohomologyPullback ℓ (f i) n m b) : a = b := by
  let A := ellPowerCoefficients.{u} ℓ n
  let F := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A
  let U (i) := Scheme.Etale.mk (f i)
  have hs : IsIso (etaleSigma U).hom := isIso_disjoint_cover f hc hd
  refine sheaf_ext_of_sigma_iso U hs F m a b ?_
  intro i
  apply injective_cohomology_iso (Y i) ((etaleAbelianPullbackConstantIso (f i)).app A) m
  exact (finiteLevelCohomologyPullback_apply ℓ (f i) n m a).symm.trans
    ((h i).trans (finiteLevelCohomologyPullback_apply ℓ (f i) n m b))

include hc hd in
/-- Joint injectivity for rational cohomology, also for an empty partition. -/
theorem injective_rational_pullback_disjoint_cover (m : ℕ) :
    Function.Injective (LinearMap.pi (fun i => rationalEllAdicCohomologyPullback ℓ (f i) m)) := by
  let r (i) := ellAdicCohomologyPullback ℓ (f i) m
  have hr : Function.Injective (LinearMap.pi r) := by
    intro a b hab
    refine ellAdicCohomology_ext X ℓ m fun n => ?_
    refine finiteLevel_ext_of_disjoint_cover f hc hd ℓ n m _ _ fun i => ?_
    exact (ellAdicProjection_pullback ℓ (f i) m n a).symm.trans
      ((congrArg (ellAdicProjection (Y i) ℓ m n) (congrFun hab i)).trans
        (ellAdicProjection_pullback ℓ (f i) m n b))
  have : Module.Flat ℤ_[ℓ] ℚ_[ℓ] := IsLocalization.flat ℚ_[ℓ] (nonZeroDivisors ℤ_[ℓ])
  exact injective_pi_baseChange ℚ_[ℓ] r hr

end EtaleCohomology.Lefschetz
