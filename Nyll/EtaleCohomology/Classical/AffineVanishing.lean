/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.Topology.KrullDimension
public import Nyll.EtaleCohomology.Classical.RationalAdic
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.TorsionVanishingBound
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.AffineFiniteType
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleCoefficientLift

/-!
# Artin vanishing on the small étale site

For an affine scheme of dimension at most `d` over a separably closed field,
the cohomological dimension bound of Stacks, Tag 0F0V, applies also to
nonconstant torsion coefficients. Transfer it to the coefficient universe
of NYLL before passing to the integral inverse limit and rationalizing.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace EtaleCohomology.Classical

local instance affineGrothendieck (T : Scheme.{u}) :
    IsGrothendieckAbelian.{u} (Sheaf T.smallEtaleTopology AddCommGrpCat.{u}) :=
  Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology.{u, u + 1, u} T AddCommGrpCat.{u}

variable {K : Type u} [Field K] [IsSepClosed K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] [IsAffine X]
    {d i : ℕ} (hd : topologicalKrullDim X ≤ d) (hi : d < i)

include f hd

/-- Artin vanishing in the coefficient universe of the Stacks duality theorems.
The dimension bound includes the empty scheme. -/
theorem isTorsionVanishingBound_of_isAffine {N : ℕ} (hN : 0 < N) :
    X.IsTorsionVanishingBound N d := by
  apply (Scheme.isTorsionVanishingBound_etaleCohomologicalDimension X hN).mono
  have h := Scheme.etaleCohomologicalDimension_le_add_of_topologicalKrullDim_le K X f d hd
  have hK := Scheme.etaleCohomologicalDimension_spec_le_zero_of_isSepClosed K
  exact_mod_cast h.trans ((add_le_add le_rfl hK).trans_eq (add_zero _))

include hi

/-- The bound for a sheaf killed by a positive integer also holds in the
original coefficient universe, without a local constancy hypothesis. -/
theorem subsingleton_sheafH_of_isAffine
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {N : ℕ} (hN : 0 < N) (hF : N • 𝟙 F = 0) :
    Subsingleton (Sheaf.H.{u} F i) := by
  have : HasSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1} :=
    Scheme.hasSheafify_smallEtaleTopology_succ X
  have : HasExt.{u + 1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) := by
    have : IsGrothendieckAbelian.{u + 1}
        (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
      Stacks.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale_objectUniverse X
    exact IsGrothendieckAbelian.hasExt _
  let Φ := sheafCompose X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u}
  have hΦ : N • 𝟙 (Φ.obj F) = 0 := Scheme.nsmul_id_obj_eq_zero Φ hF
  apply (subsingleton_smallEtaleSheafH_ulift_iff X F i).mp
  exact isTorsionVanishingBound_of_isAffine f hd hN (Φ.obj F)
    ((Scheme.forall_nsmul_eq_zero_iff_nsmul_id_eq_zero _).mpr hΦ) i (by exact_mod_cast hi)

/-- Vanishing of the original finite levels, including residue characteristic
coefficients. Primality is unnecessary at a single finite level. -/
theorem subsingleton_finiteLevelCohomology_of_isAffine {ℓ : ℕ} (hℓ : 0 < ℓ) (r : ℕ) :
    Subsingleton (finiteLevelCohomology X ℓ r i) := by
  let C := constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}
  have : C.Additive := Functor.additive_of_preserves_binary_products C
  refine subsingleton_sheafH_of_isAffine f hd hi (C.obj (ellPowerCoefficients ℓ r))
    (pow_pos hℓ (r + 1)) (Scheme.nsmul_id_obj_eq_zero C ?_)
  refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_)
  exact ZModModule.char_nsmul_eq_zero (ℓ ^ (r + 1)) x

/-- The inverse limit vanishes level by level. -/
theorem subsingleton_ellAdicCohomology_of_isAffine (ℓ : ℕ) [Fact ℓ.Prime] :
    Subsingleton (ellAdicCohomology X ℓ i) := by
  refine ⟨fun _ _ => ellAdicCohomology_ext X ℓ i fun r => ?_⟩
  have := subsingleton_finiteLevelCohomology_of_isAffine f hd hi (Fact.out : ℓ.Prime).pos r
  exact Subsingleton.elim _ _

/-- Rational étale cohomology of the affine scheme vanishes above its dimension. -/
theorem subsingleton_rationalEllAdicCohomology_of_isAffine (ℓ : ℕ) [Fact ℓ.Prime] :
    Subsingleton (rationalEllAdicCohomology ℓ X i) := by
  have := subsingleton_ellAdicCohomology_of_isAffine f hd hi ℓ
  exact inferInstanceAs (Subsingleton (ℚ_[ℓ] ⊗[ℤ_[ℓ]] ellAdicCohomology X ℓ i))

end EtaleCohomology.Classical
