/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.BoundaryLifts
public import Nyll.EtaleCohomology.Classical.FrameOverlap
public import Nyll.EtaleCohomology.Classical.GenericUnitOpenCohomology
public import Nyll.EtaleCohomology.Classical.InvertibleAdicCycleClass

/-!
# Inverse image of a first Chern class

The construction using rational frames on integral schemes is functorial
under every morphism between them. In particular the comparison applies
to the inclusion of a smooth integral hyperplane section.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Scheme.Modules
open EtaleCohomology.Classical

namespace EtaleCohomology

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) {L : X.Modules} (hL : IsInvertible L)

/-- Pullback preserves the class of an invertible module in étale H¹ of the
multiplicative group, without a hypothesis on generic points. -/
theorem invertibleModuleMultiplicativeGroupH1_pullback :
    etaleMultiplicativeGroupCohomologyPullback f 1 (invertibleModuleMultiplicativeGroupH1 hL) =
      invertibleModuleMultiplicativeGroupH1 (hL.pullback f) := by
  unfold invertibleModuleMultiplicativeGroupH1
  refine (map_neg (etaleMultiplicativeGroupCohomologyPullback f 1) _).trans (congrArg Neg.neg ?_)
  refine (congrArg (Sheaf.H.map (etaleMultiplicativeGroupPullback f) 1)
    (genericUnitBoundary_zero_exactPullback f (invertibleModuleGenericUnitH0 hL))).trans ?_
  choose U s hu hs using fun y : Y => hL.exists_frameSection (f y)
  let V := fun y : Y => f ⁻¹ᵁ U y
  have (y : Y) : Nonempty (U y) := ⟨⟨f y, hu y⟩⟩
  have (y : Y) : Nonempty (f ⁻¹ᵁ U y) := ⟨⟨y, hu y⟩⟩
  let S := etaleGenericUnitShortComplex X
  let a := fun y => pullbackOpenSection f S.X₂ (U y)
    (invertibleFrameLift hL (U y) (s y) (hs y))
  let b := fun y => invertibleFrameLift (hL.pullback f) (V y)
    (pullbackLocalSection f (s y)) ((hs y).pullbackLocalSection f)
  refine boundary_eq_of_local_lifts (S := S.map (etaleAbelianPullback f))
    (T := etaleGenericUnitShortComplex Y) (etaleMultiplicativeGroupPullback f) V a b
    (fun y z => invertibleFrameLift_overlap f hL (s y) (s z) (hs y) (hs z))
    ((etaleGenericUnitShortComplex_shortExact X).map_of_exact (etaleAbelianPullback f))
    (etaleGenericUnitShortComplex_shortExact Y) (fun y => hu y)
    (etaleAbelianCohomologyPullbackMap f (etaleGenericUnitQuotient X) 0
      (invertibleModuleGenericUnitH0 hL)) (invertibleModuleGenericUnitH0 (hL.pullback f)) ?_ ?_
  · intro y
    exact (pullbackOpenSection_map f S.g (U y) _).trans
      ((congrArg (pullbackOpenSection f S.X₃ (U y))
        (invertibleFrameLift_class hL (U y) (s y) (hs y))).trans
          (evaluateOpen_pullback f _ (U y) _).symm)
  · intro y
    exact invertibleFrameLift_class (hL.pullback f) (V y) _ ((hs y).pullbackLocalSection f)

/-- Naturality of the rational first Chern class in geometric coordinates. -/
theorem rationalInvertibleModuleCycleClass_pullback {K : Type u} [Field K] [IsAlgClosed K]
    (c : X ⟶ Spec (.of K)) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K)) :
    rationalEllAdicCohomologyPullback ℓ f 2 (rationalInvertibleModuleCycleClass c ℓ hℓ hL) =
      rationalInvertibleModuleCycleClass (f ≫ c) ℓ hℓ (hL.pullback f) := by
  unfold rationalInvertibleModuleCycleClass
  rw [rationalKummerBoundary_pullback, invertibleModuleMultiplicativeGroupH1_pullback]

end EtaleCohomology
