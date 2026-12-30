/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.Components
public import Nyll.EtaleCohomology.Duality.ProperFiniteness
import Nyll.EtaleCohomology.Classical.ConstantModuleComparison
import Nyll.EtaleCohomology.Classical.ConstantConnecting
import Nyll.EtaleCohomology.Classical.AdicProjection

/-!
# Vanishing beyond the upper Lefschetz degree

The prime coefficient bound in Poincaré duality propagates by the
coefficient sequence to every finite level. Passage to the inverse limit
and the component comparison also handle the empty scheme.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open EtaleCohomology.Classical EtaleCohomology.Duality
open Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor
open scoped TensorProduct

namespace EtaleCohomology.Lefschetz

attribute [local instance] constantSheaf_preservesFiniteLimits

local instance (priority := high) (T : Scheme.{u}) :
    HasExt.{u} (Sheaf T.smallEtaleTopology AddCommGrpCat.{u}) := by
  have : IsGrothendieckAbelian.{u} (Sheaf T.smallEtaleTopology AddCommGrpCat.{u}) :=
    Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology.{u, u + 1, u} T AddCommGrpCat.{u}
  exact IsGrothendieckAbelian.hasExt _

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : k)) {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p]
    (n : ℕ) [SmoothOfRelativeDimension n p] {i : ℕ} (hi : 2 * n < i)

include hℓ p hi in
private theorem finiteLevel_above_top [ConnectedSpace X] (r : ℕ) :
    Subsingleton (finiteLevelCohomology X ℓ r i) := by
  have hzero : Subsingleton (finiteLevelCohomology X ℓ 0 i) := by
    obtain ⟨_, _, hv⟩ := exists_perfectTrace_of_smooth_proper hℓ p n
    let O := unitSheaf (X := X) ℓ
    have : Subsingleton (Ext.{u + 1} O O i) := hv i hi
    have hN (N : ℕ) (hN : N = ℓ) :
        Subsingleton (Sheaf.H.{u} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} (ZMod N)))) i) := by
      subst N
      exact (constantModuleExtAddEquiv (ZMod ℓ) X i).surjective.subsingleton
    exact hN (ℓ ^ (0 + 1)) (pow_one ℓ)
  induction r with
  | zero => exact hzero
  | succ r ih =>
    obtain ⟨j, w, hs⟩ := ellPowerReduction_shortExact.{u} (Fact.out : ℓ.Prime).pos r
    let F := constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}
    have h (x : finiteLevelCohomology X ℓ (r + 1) i) : x = 0 := by
      have hx : finiteLevelReduction X ℓ r i x = 0 := Subsingleton.elim _ _
      obtain ⟨t, ht⟩ := Sheaf.H.longSequence_exact₂ (hs.map_of_exact F) x hx
      let g : finiteLevelCohomology X ℓ 0 i →+ finiteLevelCohomology X ℓ (r + 1) i :=
        Sheaf.H.map (F.map j) i
      change g t = x at ht
      exact ht.symm.trans ((congrArg g (hzero.elim t 0)).trans (map_zero g))
    exact ⟨fun x y => (h x).trans (h y).symm⟩

include hℓ p hi in
private theorem connected_above_top [ConnectedSpace X] :
    Subsingleton (rationalEllAdicCohomology ℓ X i) := by
  have : Subsingleton (ellAdicCohomology X ℓ i) := by
    refine ⟨fun _ _ => ellAdicCohomology_ext X ℓ i fun r => ?_⟩
    have := finiteLevel_above_top hℓ p n hi r
    exact Subsingleton.elim _ _
  exact inferInstanceAs (Subsingleton (ℚ_[ℓ] ⊗[ℤ_[ℓ]] ellAdicCohomology X ℓ i))

include hℓ p hi in
/-- Rational cohomology vanishes strictly above twice the pure dimension.
In particular the upper term in Hard Lefschetz is zero for exponents
greater than the dimension. -/
theorem subsingleton_rationalEllAdicCohomology_above_top :
    Subsingleton (rationalEllAdicCohomology ℓ X i) := by
  have := SmoothOfRelativeDimension.smooth n p
  have := noetherian_of_proper_over_field p
  let hd := fun x => (Smooth.isDomain_and_isIntegrallyClosed_stalk_of_field p x).1
  refine ⟨fun x y => (bijective_component_restriction (ℓ := ℓ) hd i).1 ?_⟩
  funext Z
  let j := X.reducedIrreducibleComponentι Z.val Z.property
  have : IsOpenImmersion j :=
    X.reducedIrreducibleComponentι_isOpenImmersion hd Z.val Z.property
  have : SmoothOfRelativeDimension n (j ≫ p) := by rw [← zero_add n]; infer_instance
  exact (connected_above_top hℓ (j ≫ p) n hi).elim _ _

end EtaleCohomology.Lefschetz
