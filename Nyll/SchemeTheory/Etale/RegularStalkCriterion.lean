/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.LocalGeometry.SmoothRegularStalks
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.LocalRing.Module
import StacksFrontier.AlgebraicGeometry.Variety.MiracleFlatEtale

/-!
# An étale neighbourhood from equal cotangent dimensions

At regular local rings the cotangent dimension is the Krull dimension.
The Stacks miracle flatness criterion therefore applies at any point
where the stalk map is formally unramified.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

theorem exists_etale_of_regular_stalks {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [IsLocallyNoetherian Y] (x : X)
    [IsRegularLocalRing (X.presheaf.stalk x)] [IsRegularLocalRing (Y.presheaf.stalk (f x))]
    (unramified : (f.stalkMap x).hom.FormallyUnramified)
    (dim : Module.finrank (IsLocalRing.ResidueField (X.presheaf.stalk x))
        (IsLocalRing.CotangentSpace (X.presheaf.stalk x)) =
      Module.finrank (IsLocalRing.ResidueField (Y.presheaf.stalk (f x)))
        (IsLocalRing.CotangentSpace (Y.presheaf.stalk (f x)))) :
    ∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ f) := by
  have h : ringKrullDim (X.presheaf.stalk x) = ringKrullDim (Y.presheaf.stalk (f x)) := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal,
      ← IsRegularLocalRing.spanFinrank_maximalIdeal,
      IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace,
      IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, dim]
  have atPoint := etaleAt_of_unramifiedAt_of_ringKrullDim_eq f x
    ((unramifiedAt_iff_formallyUnramified_stalkMap f x).mpr unramified) h
  obtain ⟨U, _, hx, et⟩ := exists_isAffineOpen_etale_comp_ι_of_etaleAt f x atPoint
  exact ⟨U, hx, et⟩

/-- In particular the criterion applies along a rational section of a smooth scheme. -/
theorem exists_etale_of_formallyUnramified_stalkMap
    {K : Type u} [Field K] {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (sY : Y ⟶ Spec (.of K)) [Smooth sX] [Smooth sY]
    (f : X ⟶ Y) (hf : f ≫ sY = sX)
    (σ : Spec (.of K) ⟶ X) (_hσ : σ ≫ sX = 𝟙 _)
    (hfu : (f.stalkMap (σ.base (IsLocalRing.closedPoint K))).hom.FormallyUnramified)
    (hdim : Module.finrank
        (IsLocalRing.ResidueField (X.presheaf.stalk (σ.base (IsLocalRing.closedPoint K))))
        (IsLocalRing.CotangentSpace (X.presheaf.stalk (σ.base (IsLocalRing.closedPoint K)))) =
      Module.finrank
        (IsLocalRing.ResidueField
          (Y.presheaf.stalk (f.base (σ.base (IsLocalRing.closedPoint K)))))
        (IsLocalRing.CotangentSpace
          (Y.presheaf.stalk (f.base (σ.base (IsLocalRing.closedPoint K)))))) :
    ∃ U : X.Opens, σ.base (IsLocalRing.closedPoint K) ∈ U ∧ Etale (U.ι ≫ f) := by
  let x : X := σ (IsLocalRing.closedPoint K)
  have : LocallyOfFiniteType (f ≫ sY) := hf.symm ▸ (inferInstance : LocallyOfFiniteType sX)
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f sY
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  have : IsRegularLocalRing (X.presheaf.stalk x) := Smooth.isRegularLocalRing_stalk_over_spec sX x
  have : IsRegularLocalRing (Y.presheaf.stalk (f x)) :=
    Smooth.isRegularLocalRing_stalk_over_spec sY (f x)
  exact exists_etale_of_regular_stalks f x hfu hdim

end AlgebraicGeometry
