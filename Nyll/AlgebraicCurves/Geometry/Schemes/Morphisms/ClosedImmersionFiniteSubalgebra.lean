/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Tactic.Choose
public import Nyll.SchemeTheory.Descent.IsClosedImmersionFgSubalgebraClosedImmersionPullbackMap

import Nyll.SchemeTheory.Descent.IsProperFgSubalgebraProperPullbackSnd
import Mathlib.Data.Finset.Order
import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.ClosedImmersion

/-! # Descending a closed immersion over a quasi-compact target

Pasting with a chart gives two cartesian squares over the same map to
the target. This identifies the local test for a closed immersion with
the Stacks base change of the chart morphism.
-/

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.IsClosedImmersion

universe u

private theorem chart_iff {S B W V U : Scheme.{u}} (m : W ⟶ V) (v : V ⟶ S)
    (i : U ⟶ V) (b : B ⟶ S)
    (k : pullback (i ≫ v) b ⟶ pullback v b)
    (hk : k ≫ pullback.fst v b = pullback.fst (i ≫ v) b ≫ i) :
    IsClosedImmersion (pullback.snd
      ((Over.pullback b).map (Over.homMk m rfl : Over.mk (m ≫ v) ⟶ Over.mk v)).left k) ↔
    IsClosedImmersion ((Over.pullback b).map
      (Over.homMk (pullback.snd m i) rfl :
        Over.mk (pullback.snd m i ≫ i ≫ v) ⟶ Over.mk (i ≫ v))).left := by
  let a : Over.mk (m ≫ v) ⟶ Over.mk v := Over.homMk m rfl
  let c : Over.mk (pullback.snd m i ≫ i ≫ v) ⟶ Over.mk (i ≫ v) :=
    Over.homMk (pullback.snd m i) rfl
  have whole := (IsPullback.of_hasPullback ((Over.pullback b).map a).left k).paste_horiz
    (overPullback_isPullback b _ _ a)
  have part := (overPullback_isPullback b _ _ c).paste_horiz (IsPullback.of_hasPullback m i)
  change IsPullback _ _ m (k ≫ pullback.fst v b) at whole
  rw [hk] at whole
  exact (property_pullback_snd_iff (P := @IsClosedImmersion) whole).symm.trans
    (property_pullback_snd_iff (P := @IsClosedImmersion) part)

public theorem exists_fg_subalgebra_of_isClosedImmersion_pullback_map_of_quasiCompact
    {A₀ : Type u} [CommRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]
    {W V : Scheme.{u}} (m : W ⟶ V) (v : V ⟶ Spec (CommRingCat.of A₀)) [QuasiCompact v]
    [QuasiCompact m] [QuasiSeparated m] [LocallyOfFiniteType m]
    (hA : ∀ mA : pullback (m ≫ v) (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))) ⟶
        pullback v (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))),
      mA ≫ pullback.fst _ _ = pullback.fst _ _ ≫ m → mA ≫ pullback.snd _ _ = pullback.snd _ _ →
      IsClosedImmersion mA)
    (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      ∀ mT : pullback (m ≫ v) (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))) ⟶
          pullback v (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T))),
        mT ≫ pullback.fst _ _ = pullback.fst _ _ ≫ m → mT ≫ pullback.snd _ _ = pullback.snd _ _ →
        IsClosedImmersion mT := by
  classical
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace v
  let 𝒰 := V.affineCover.finiteSubcover
  let a : Over.mk (m ≫ v) ⟶ Over.mk v := Over.homMk m rfl
  let U (j : 𝒰.I₀) := Over.mk (𝒰.f j ≫ v)
  let W' (j : 𝒰.I₀) := Over.mk (pullback.snd m (𝒰.f j) ≫ 𝒰.f j ≫ v)
  let c (j : 𝒰.I₀) : W' j ⟶ U j := Over.homMk (pullback.snd m (𝒰.f j)) rfl
  have test {B : Scheme.{u}} (b : B ⟶ Spec (.of A₀)) :
      IsClosedImmersion ((Over.pullback b).map a).left ↔
        ∀ j, IsClosedImmersion ((Over.pullback b).map (c j)).left := by
    let 𝒱 := Scheme.Pullback.openCoverOfLeft 𝒰 v b
    have localTest (j : 𝒰.I₀) :=
      chart_iff m v (𝒰.f j) b (𝒱.f j) (by
        erw [Scheme.Pullback.openCoverOfLeft_f]
        exact pullback.lift_fst _ _ _)
    constructor
    · intro h j
      exact (localTest j).mp (MorphismProperty.of_isPullback (P := @IsClosedImmersion)
        (IsPullback.of_hasPullback _ _) h)
    · intro h
      apply IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion) 𝒱
      exact fun j => (localTest j).mpr (h j)
  let b := SubalgebraStages.specHomTop (A₀ := A₀) (A := A)
  have limit := (test b).mp (hA ((Over.pullback b).map a).left
    (overPullback_map_left_fst b a) (overPullback_map_left_snd b a))
  let S := FGSubalgebra.stages A₀ A
  have chart (j : 𝒰.I₀) : ∃ T : FGSubalgebra A₀ A,
      IsClosedImmersion ((Over.pullback (SubalgebraStages.specHom S T)).map (c j)).left := by
    have : CompactSpace (U j).left := inferInstanceAs (CompactSpace (𝒰.X j))
    have : QuasiSeparatedSpace (U j).left := inferInstanceAs (QuasiSeparatedSpace (𝒰.X j))
    have : CompactSpace (W' j).left :=
      QuasiCompact.compactSpace_of_compactSpace (pullback.snd m (𝒰.f j))
    have : QuasiSeparatedSpace (W' j).left :=
      quasiSeparatedSpace_of_quasiSeparated (pullback.snd m (𝒰.f j))
    obtain ⟨T, fg, _, closed⟩ := FGSubalgebra.descend_property (R := A₀) (A := A)
      @IsClosedImmersion @LocallyOfFiniteType (c j)
      (inferInstanceAs (LocallyOfFiniteType (pullback.snd m (𝒰.f j)))) (limit j) s
      (fun i X Y n cx sx cy sy ft cl =>
        exists_isClosedImmersion_baseChange_of_isLimit (FGSubalgebra.specDiagram A₀ A)
          (FGSubalgebra.specCone A₀ A) (FGSubalgebra.nonempty_isLimit_specCone A₀ A).some i X Y n)
    exact ⟨⟨T, fg⟩, closed⟩
  choose T hT using chart
  let seed : FGSubalgebra A₀ A := ⟨Algebra.adjoin A₀ (s : Set A), Subalgebra.fg_adjoin_finset s⟩
  obtain ⟨B, hb⟩ := Finset.exists_le (insert seed (Finset.univ.image T))
  have sub : Algebra.adjoin A₀ (s : Set A) ≤ B.val := hb seed (Finset.mem_insert_self ..)
  refine ⟨B.val, B.property, Set.Subset.trans Algebra.subset_adjoin sub, ?_⟩
  intro z hz hz'
  let t := SubalgebraStages.specHom S B
  have same : z = ((Over.pullback t).map a).left :=
    pullback.hom_ext (hz.trans (overPullback_map_left_fst t a).symm)
      (hz'.trans (overPullback_map_left_snd t a).symm)
  rw [same]
  apply (test t).mpr
  intro j
  have le : T j ≤ B :=
    hb _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem T (Finset.mem_univ j)))
  have later := overPullback_map_comp @IsClosedImmersion (SubalgebraStages.specHom S (T j))
    (SubalgebraStages.specTrans S le) (c j) (hT j)
  rw [SubalgebraStages.specTrans_specHom] at later
  exact later

end AlgebraicGeometry.IsClosedImmersion
