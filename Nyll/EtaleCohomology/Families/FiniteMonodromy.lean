/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.FibreCohomology
public import Nyll.EtaleCohomology.Families.FibreAction
public import Nyll.EtaleCohomology.Families.LocalSystem
public import Nyll.EtaleCohomology.Families.SectionRestriction
public import Nyll.EtaleCohomology.Lefschetz.InvariantEdge
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GaloisCategory.InertiaDiagram

/-!
# Monodromy of an actual smooth proper fibre

Transport the continuous finite action on the higher direct image to
the finite coefficient cohomology of a specified pullback square.
The comparison is made simultaneously for all powers of the prime,
so the same finite actions define the rational representation.
Over an affine curve, the invariant cycles are exactly the restrictions
of classes on the smooth total space.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory
open Stacks.EtaleCohomology Stacks.ConstantSheaf EtaleCohomology.Classical
open EtaleCohomology.Lefschetz
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- The absolute Galois group of the chosen separably closed point is trivial. -/
theorem subsingleton_point_group (y : GeometricPoint (Spec (.of Ω))) :
    Subsingleton (EtaleFundamentalGroup (Spec (.of Ω)) y) := by
  have : IsSepClosed (IsLocalRing.ResidueField Ω) := IsSepClosed.of_ringEquiv
    (RingEquiv.ofBijective (IsLocalRing.residue Ω)
      ⟨(IsLocalRing.residue Ω).injective, Ideal.Quotient.mk_surjective⟩).symm
  exact subsingleton_etaleFundamentalGroup_of_isSepClosed_residueField Ω y

attribute [local instance] subsingleton_point_group

variable (B : BigEtaleSite.{u}) (Y : B.Scheme) [ConnectedSpace Y.obj]
    (hΩ : B.Contains (Spec (.of Ω))) (b : Spec (.of Ω) ⟶ Y.obj)
    (y : GeometricPoint (Spec (.of Ω))) {X T : Scheme.{u}}
    (g : X ⟶ Y.obj) [IsProper g] [Smooth g] (h : T ⟶ Spec (.of Ω)) (e : T ⟶ X)
    (sq : IsPullback e h g b) {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : Γ(X, ⊤))) (i : ℕ)

/-- The indicated fibre morphism in the chosen bounded site. -/
abbrev boundedPoint : (⟨Spec (.of Ω), hΩ⟩ : B.Scheme) ⟶ Y := ObjectProperty.homMk b

omit [ConnectedSpace Y.obj] in
include hℓ in
/-- The finite system of higher direct images with cyclic coefficients. -/
theorem isFiniteSystem_level (r : ℕ) :
    IsFiniteSystem B Y (((smallEtalePushforwardAb g).rightDerived i).obj
      ((liftedConstant X).obj (ellPowerCoefficients ℓ r))) :=
  finiteLocallyConstant_directImage B Y g (ℓ ^ (r + 1))
    (by rw [Nat.cast_pow]; exact hℓ.pow _) i

/-- The additive comparison between fibre cohomology and the module at
the geometric point in the Galois category. -/
def monodromyEquiv (r : ℕ) :
    finiteLevelCohomology T ℓ r i ≃+
      (sectionModule B Y (y.map b) (isFiniteSystem_level B Y g hℓ i r)).obj.obj.obj.V :=
  (levelFibreEquiv b g h e sq ℓ i r).trans
    (pointSections B (boundedPoint B Y hΩ b) y (isFiniteSystem_level B Y g hℓ i r))

/-- The finite action on the original cohomology group of the fibre. -/
def finiteMonodromy (r : ℕ) :
    Representation ℤ_[ℓ] (EtaleFundamentalGroup Y.obj (y.map b))
      (finiteLevelCohomology T ℓ r i) :=
  fibreAction (sectionModule B Y (y.map b) (isFiniteSystem_level B Y g hℓ i r)).obj.obj.obj
    (monodromyEquiv B Y hΩ b y g h e sq hℓ i r)

section

variable {r j s : ℕ}
    (a : ((smallEtalePushforwardAb g).rightDerived i).obj
        ((liftedConstant X).obj (ellPowerCoefficients ℓ r)) ⟶
      ((smallEtalePushforwardAb g).rightDerived j).obj
        ((liftedConstant X).obj (ellPowerCoefficients ℓ s)))
    (u : finiteLevelCohomology T ℓ r i → finiteLevelCohomology T ℓ s j)
    (hu : ∀ z, levelFibreEquiv b g h e sq ℓ j s (u z) =
      levelFibreEquiv b g h e sq ℓ i r z ≫ (smallEtalePullbackAb b).map a)

include hu
/-- A map on fibres coming from a map of direct images agrees with the
map on the associated finite modules. -/
theorem monodromyEquiv_map (z : finiteLevelCohomology T ℓ r i) :
    monodromyEquiv B Y hΩ b y g h e sq hℓ j s (u z) =
      (sectionModuleMap B (isFiniteSystem_level B Y g hℓ i r)
        (isFiniteSystem_level B Y g hℓ j s) a (y.map b)).hom.hom.hom.hom
          (monodromyEquiv B Y hΩ b y g h e sq hℓ i r z) := by
  unfold monodromyEquiv
  rw [AddEquiv.trans_apply, hu]
  exact pointSections_naturality B (boundedPoint B Y hΩ b) y
    (isFiniteSystem_level B Y g hℓ i r) (isFiniteSystem_level B Y g hℓ j s) a
    (levelFibreEquiv b g h e sq ℓ i r z)

/-- Every operation induced by a morphism of higher direct images
intertwines the monodromy actions, including changes of level and degree. -/
theorem finiteMonodromy_map (σ : EtaleFundamentalGroup Y.obj (y.map b))
    (z : finiteLevelCohomology T ℓ r i) :
    finiteMonodromy B Y hΩ b y g h e sq hℓ j s σ (u z) =
      u (finiteMonodromy B Y hΩ b y g h e sq hℓ i r σ z) := by
  have hi := isFiniteSystem_level B Y g hℓ i r
  have hj := isFiniteSystem_level B Y g hℓ j s
  let A := sectionModuleMap B hi hj a (y.map b)
  exact fibreAction_naturality
    (sectionModule B Y (y.map b) hj).obj.obj.obj (monodromyEquiv B Y hΩ b y g h e sq hℓ j s)
    (sectionModule B Y (y.map b) hi).obj.obj.obj (monodromyEquiv B Y hΩ b y g h e sq hℓ i r)
    A.hom.hom.hom u
    (monodromyEquiv_map B Y hΩ b y g h e sq hℓ i a u hu) σ z

end

/-- Geometric monodromy commutes with the actual reduction maps. -/
theorem finiteMonodromy_reduction (r : ℕ) (σ : EtaleFundamentalGroup Y.obj (y.map b))
    (x : finiteLevelCohomology T ℓ (r + 1) i) :
    finiteMonodromy B Y hΩ b y g h e sq hℓ i r σ (finiteLevelReduction T ℓ r i x) =
      finiteLevelReduction T ℓ r i (finiteMonodromy B Y hΩ b y g h e sq hℓ i (r + 1) σ x) :=
  finiteMonodromy_map B Y hΩ b y g h e sq hℓ i (imageReduction g ℓ i r)
    (finiteLevelReduction T ℓ r i) (levelFibreEquiv_reduction b g h e sq ℓ i r) σ x

/-- Rational monodromy on a specified fibre with no field of
definition for the base scheme required. -/
def rationalMonodromy :
    Representation ℚ_[ℓ] (EtaleFundamentalGroup Y.obj (y.map b))
      (rationalEllAdicCohomology ℓ T i) :=
  scalarExtension ℚ_[ℓ] (integralMonodromy
    (finiteMonodromy B Y hΩ b y g h e sq hℓ i)
    (finiteMonodromy_reduction B Y hΩ b y g h e sq hℓ i))

/-- The finite-level edge theorem on an affine curve, expressed directly
in terms of the pullback from the total space of the family. -/
theorem range_finiteLevel_fibre_eq_invariants {k : Type u} [Field k] [IsSepClosed k]
    (p : Y.obj ⟶ Spec (.of k)) [LocallyOfFiniteType p] [IsAffine Y.obj]
    (hd : topologicalKrullDim Y.obj ≤ (1 : ℕ)) (r : ℕ) :
    LinearMap.range (finiteLevelCohomologyPullback ℓ e r i) =
      (finiteMonodromy B Y hΩ b y g h e sq hℓ i r).invariants := by
  apply Submodule.ext
  intro x
  rw [mem_range_finiteLevel_fibre_iff b g h e sq ℓ i p hd, finiteMonodromy,
    mem_fibreAction_invariants_iff]
  exact mem_range_pullSection_iff B (boundedPoint B Y hΩ b) y
    (isFiniteSystem_level B Y g hℓ i r) (levelFibreEquiv b g h e sq ℓ i r x)

end EtaleCohomology.Families
