/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisedAbelianScheme
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.OModulePresheafEulerChar
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Vanishing.SectionsTopEquivH0Modules
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.FinrankModulesPullbackEq

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.FibreH0RankEqPullback

/-! # Global sections on the identity fibre -/

@[expose] public section

universe u
open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme.Modules

open Scheme.TwoAffineOpenCover

theorem geomFibreH0Finrank_id_eq_finrank_sections
    (k : Type u) [Field k] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (M : A.Modules) (_hM : Scheme.Modules.IsInvertible M) :
    Scheme.Modules.geomFibreH0Finrank f M k (RingHom.id k) =
      (let := moduleSectionsOfHom f M ⊤; Module.finrank k Γ(M, ⊤)) := by
  let i := Spec.map (CommRingCat.ofHom (RingHom.id k))
  have eq : i = 𝟙 (Spec (.of k)) := by
    unfold i
    rw [CommRingCat.ofHom_id, Spec.map_id]
  have : IsIso i := eq.symm ▸ (inferInstance : IsIso (𝟙 (Spec (.of k))))
  exact rankOnIso f (Limits.pullback.fst f i) (Limits.pullback.snd f i)
    (by rw [Limits.pullback.condition, eq, Category.comp_id]) M

end AlgebraicGeometry.Scheme.Modules
