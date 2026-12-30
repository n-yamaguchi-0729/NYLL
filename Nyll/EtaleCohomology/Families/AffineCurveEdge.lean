/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.DirectImageSections
public import Nyll.EtaleCohomology.Classical.AffineVanishing
public import Nyll.EtaleCohomology.Families.EdgeMap

/-!
# The edge argument over an affine curve

Global sections of the higher direct images lift to classes on the
total space. The original coefficients are killed by a positive integer.
We use Artin vanishing on the base only for their direct images, since
the other coefficients in an injective resolution need not be torsion.
-/

public section

universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard

variable {X Y : Scheme.{u}} (g : X ⟶ Y)

/-- Global sections lift when the higher direct images have no
cohomology above degree one. -/
theorem surjective_edgeMap_of_directImage_vanishing
    (K : Sheaf (smallEtaleTopology X) Ab.{u + 1})
    (h : ∀ n a, Subsingleton (Sheaf.H.{u + 1}
      (((smallEtalePushforwardAb g).rightDerived n).obj K) (a + 2))) (n : ℕ) :
    Function.Surjective (edgeMap g n K) := by
  induction n generalizing K with
  | zero =>
    intro x
    exact ⟨(edgeZeroEquiv g K).symm x, (edgeMap_zero g K _).trans
      ((edgeZeroEquiv g K).apply_symm_apply x)⟩
  | succ n ih =>
    intro x
    obtain ⟨lift, hv⟩ := lift_directImageδ_hull g (sectionSource Y) K h
    obtain ⟨y, rfl⟩ := lift n x
    obtain ⟨z, rfl⟩ := ih _ hv y
    exact ⟨z.comp (injectiveHullSeq_shortExact K).extClass rfl,
      edgeMap_boundary g (injectiveHullSeq_shortExact K) n z⟩

/-- The required bound for a family over an affine base of dimension at
most one. It is enough that the original sheaf be killed by a positive
integer, since higher direct images are additive functors. -/
theorem subsingleton_higherDirectImage_of_affineCurve {k : Type u} [Field k] [IsSepClosed k]
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [IsAffine Y]
    (hd : topologicalKrullDim Y ≤ (1 : ℕ)) {N : ℕ} (hN : 0 < N)
    (K : Sheaf (smallEtaleTopology X) Ab.{u + 1}) (hK : N • 𝟙 K = 0) (n a : ℕ) :
    Subsingleton (Sheaf.H.{u + 1}
      (((smallEtalePushforwardAb g).rightDerived n).obj K) (a + 2)) := by
  have : ((smallEtalePushforwardAb g).rightDerived n).Additive :=
    (Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives
      (smallEtalePushforwardAb g)).additive n
  have hn := Scheme.nsmul_id_obj_eq_zero ((smallEtalePushforwardAb g).rightDerived n) hK
  exact Classical.isTorsionVanishingBound_of_isAffine p hd hN _
    ((Scheme.forall_nsmul_eq_zero_iff_nsmul_id_eq_zero _).mpr hn) _
    (by exact_mod_cast (show 1 < a + 2 by omega))

/-- The Leray edge map is onto over an affine curve over a separably
closed field. The morphism to the curve is arbitrary. -/
theorem surjective_edgeMap_of_affineCurve {k : Type u} [Field k] [IsSepClosed k]
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [IsAffine Y]
    (hd : topologicalKrullDim Y ≤ (1 : ℕ)) {N : ℕ} (hN : 0 < N)
    (K : Sheaf (smallEtaleTopology X) Ab.{u + 1}) (hK : N • 𝟙 K = 0) (n : ℕ) :
    Function.Surjective (edgeMap g n K) :=
  surjective_edgeMap_of_directImage_vanishing g K
    (subsingleton_higherDirectImage_of_affineCurve g p hd hN K hK) n

end EtaleCohomology.Families
