/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.FiniteMonodromy
public import Nyll.EtaleCohomology.Families.LimitContinuity
import Nyll.EtaleCohomology.Classical.AdicFiniteness
import Nyll.EtaleCohomology.Classical.AdicProjection

/-!
# Rational monodromy of a smooth proper family

The base can be arithmetic or geometric. Continuity uses the actual
finite discrete modules coming from the higher direct images and
finiteness of the special fibre cohomology modulo the prime.
-/

public section

universe u v w

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory
open Stacks.EtaleCohomology Stacks.ConstantSheaf EtaleCohomology.Classical
open EtaleCohomology.Lefschetz
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard subsingleton_point_group
  discreteForget₂Type discreteForget₂AddCommGrpCat

private theorem locallyConstant_at_discrete_point {G : Type v} {V : Type w}
    [TopologicalSpace G] [TopologicalSpace V] [DiscreteTopology V]
    (a : G × V → V) (ha : Continuous a) (x : V) :
    IsLocallyConstant fun g => a (g, x) := by
  have hx : Continuous fun g : G => (g, x) := continuous_id.prodMk continuous_const
  exact (IsLocallyConstant.iff_continuous _).mpr (ha.comp hx)

private theorem orbit_locallyConstant {G : Type v} [Group G] [TopologicalSpace G]
    (M : ContinuousGAddCommGrp.{v, w} G) (x : M.obj.obj.V) :
    IsLocallyConstant fun g => (M.obj.obj.ρ g).asHom x := by
  let T : TopCat.{w} := (forget₂ AddCommGrpCat TopCat).obj M.obj.obj.V
  have : DiscreteTopology T := ⟨rfl⟩
  exact locallyConstant_at_discrete_point (G := G) (V := T)
    (fun p => (forget₂ AddCommGrpCat TopCat).map (M.obj.obj.ρ p.1).asHom p.2)
    ((Action.isContinuous_def M.obj.obj).mp M.obj.property) x

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (B : BigEtaleSite.{u}) (Y : B.Scheme) [ConnectedSpace Y.obj]
    (hΩ : B.Contains (Spec (.of Ω))) (b : Spec (.of Ω) ⟶ Y.obj)
    (y : GeometricPoint (Spec (.of Ω))) {X T : Scheme.{u}}
    (g : X ⟶ Y.obj) [IsProper g] [Smooth g] (h : T ⟶ Spec (.of Ω)) (e : T ⟶ X)
    (sq : IsPullback e h g b) {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : Γ(X, ⊤))) (i : ℕ)

/-- The map from the étale fundamental group to the orbit of a class
at a finite level is locally constant. -/
theorem locallyConstant_finiteMonodromy (r : ℕ) (x : finiteLevelCohomology T ℓ r i) :
    IsLocallyConstant fun σ => finiteMonodromy B Y hΩ b y g h e sq hℓ i r σ x := by
  let M := sectionModule B Y (y.map b) (isFiniteSystem_level B Y g hℓ i r)
  let E := monodromyEquiv B Y hΩ b y g h e sq hℓ i r
  exact (orbit_locallyConstant M.obj (E x)).comp E.symm

/-- The rational representation of the arithmetic fundamental group
has continuous matrix coefficients. -/
theorem continuousCoefficients_rationalMonodromy (hf : Finite (finiteLevelCohomology T ℓ 0 i)) :
    ContinuousCoefficients (rationalMonodromy B Y hΩ b y g h e sq hℓ i) := by
  have := finite_ellAdicCohomology_of_mod T ℓ i hf
  have hi : Function.Injective fun x : ellAdicCohomology T ℓ i =>
      fun r => ellAdicProjectionLinear T ℓ i r x :=
    fun _ _ he => ellAdicCohomology_ext T ℓ i (congrFun he)
  exact continuousCoefficients_scalarExtension (ellAdicProjectionLinear T ℓ i) hi
    (finiteLevelCohomology_nsmul_eq_zero T ℓ i)
    (integralMonodromy _ (finiteMonodromy_reduction B Y hΩ b y g h e sq hℓ i))
    (fun r x => locallyConstant_finiteMonodromy B Y hΩ b y g h e sq hℓ i r (x.val r))

end EtaleCohomology.Families
