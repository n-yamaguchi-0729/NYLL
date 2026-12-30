/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Descent.FgSubalgebraHomPullback
public import Nyll.SchemeTheory.ProjectiveSpace.AmpleRestriction
import StacksFrontier.AlgebraicGeometry.AmpleLimit.Unconditional
import StacksFrontier.AlgebraicGeometry.AmplePullback.Basic
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.RankPullbackFree
import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower

/-!
# Descending an ample pullback to a finite coefficient stage

Keep the target and its invertible sheaf fixed. Descend the morphism
first, then descend ampleness along the very same system of pullbacks.
This lets us use a projective embedding without choosing equations for
the descended closed immersion.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

/-- Read the rank-one local bases of an invertible sheaf as actual
pullback trivializations of a scheme module. -/
theorem isInvertible_of_stacksLine {X : Scheme.{u}} (L : X.Modules)
    (hL : Stacks.Ample.IsInvertibleModule X L) : IsInvertible L := by
  apply (isLocallyFreeOfRank_one_iff_isInvertible L).mp
  refine ⟨fun x => ?_⟩
  have h := Stacks.ModuleDescent.isFiniteLocallyFreeOfRank_one_of_isInvertible X L hL
  obtain ⟨q, hq, hrank⟩ := h.exists_isFiniteLocallyFreeOfRankData
  have hsup : iSup q.X = ⊤ := (Opens.coversTop_iff X q.X).1 q.coversTop
  have hx : x ∈ iSup q.X := by rw [hsup]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  let W : X.Opens := q.X i
  let I := (q.generators i).I
  let e : I ≃ ULift.{u} (Fin 1) := (hrank i).some.trans Equiv.ulift.symm
  let t := restrictIsoFreeOfOverIso L W I (@asIso _ _ _ _ (q.generators i).π (hq.isIso i))
  exact ⟨W, hi, ⟨(restrictFunctorIsoPullback W.ι).symm.app L ≪≫ t ≪≫
    _root_.SheafOfModules.freeFunctor.mapIso e.toIso⟩⟩

/-- Ample invertible sheaves remain ample after affine base change. -/
theorem IsInvertible.isAmple_pullback_of_isAffineHom {X Y : Scheme.{u}} {L : X.Modules}
    (hL : IsInvertible L) (ha : @IsAmple X L hL.stacksLine) (i : Y ⟶ X) [IsAffineHom i] :
    @IsAmple Y ((Modules.pullback i).obj L) (hL.pullback i).stacksLine := by
  let : Stacks.Ample.IsInvertibleModule X L := hL.stacksLine
  let : Stacks.Ample.IsInvertibleModule Y ((Modules.pullback i).obj L) := (hL.pullback i).stacksLine
  apply (Stacks.AmpleBridge.isAmple_iff_isAmple Y _).mp
  exact Stacks.AmplePullback.isAmple_modulePullback_of_isAffineHom i L
    ((Stacks.AmpleBridge.isAmple_iff_isAmple X L).mpr ha)

/-- Transport ampleness along an isomorphism of invertible modules. -/
theorem IsInvertible.isAmple_of_iso {X : Scheme.{u}} {L M : X.Modules}
    (hL : IsInvertible L) (hM : IsInvertible M) (e : L ≅ M)
    (ha : @IsAmple X L hL.stacksLine) : @IsAmple X M hM.stacksLine := by
  let : Stacks.Ample.IsInvertibleModule X L := hL.stacksLine
  let : Stacks.Ample.IsInvertibleModule X M := hM.stacksLine
  apply (Stacks.AmpleBridge.isAmple_iff_isAmple X _).mp
  exact (Stacks.RelativeVeryAmple.isAmple_congr _ _ e).mp
    ((Stacks.AmpleBridge.isAmple_iff_isAmple X L).mpr ha)

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.SubalgebraStages

open Scheme.Modules

variable {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
  {X Y : Scheme.{u}} (f : X ⟶ Spec (.of R)) [QuasiCompact f] [QuasiSeparated f]
  (p : Y ⟶ Spec (.of R)) [LocallyOfFinitePresentation p]

/-- A map to a scheme of finite presentation and an ample pullback
can be spread out simultaneously over a finitely generated subalgebra. -/
theorem exists_ample_stage (g : pullback f (specHomTop (A := K)) ⟶ Y)
    (hg : g ≫ p = pullback.fst f _ ≫ f)
    {M : Y.Modules} (hM : IsInvertible M)
    (ha : @IsAmple _ ((Scheme.Modules.pullback g).obj M) (hM.pullback g).stacksLine) :
    ∃ (T : Subalgebra R K), T.FG ∧
      ∃ (U : Scheme.{u}) (q : U ⟶ Spec (.of T)) (a : U ⟶ X)
          (b : pullback f (specHomTop (A := K)) ⟶ U) (h : U ⟶ Y),
        IsPullback a q f (Spec.map (CommRingCat.ofHom (algebraMap R T))) ∧
        IsPullback b (pullback.snd f _) q (Spec.map (CommRingCat.ofHom (algebraMap T K))) ∧
        b ≫ h = g ∧ @IsAmple U ((Scheme.Modules.pullback h).obj M)
          (hM.pullback h).stacksLine := by
  classical
  let S := finsetStages (A₀ := R) (∅ : Finset K)
  have hc : ∀ x : K, ∃ i, x ∈ S i := mem_some_finsetStages ∅
  obtain ⟨i, u, hu, -⟩ := descend_component S f hc p g hg
  let D := diagram S f
  let C := cone S f
  let N := (Scheme.Modules.pullback u).obj M
  have hN : IsInvertible N := hM.pullback u
  let : Stacks.Ample.IsInvertibleModule (D.obj i) N := hN.stacksLine
  have hA : @IsAmple C.pt ((Scheme.Modules.pullback (C.π.app i)).obj N)
      (hN.pullback (C.π.app i)).stacksLine := by
    apply (hM.pullback g).isAmple_of_iso (hN.pullback (C.π.app i)) _ ha
    exact (pullbackCongr hu.symm).app M ≪≫ (pullbackComp (C.π.app i) u).symm.app M
  obtain ⟨j, v, hv⟩ :=
    Stacks.AlgebraicGeometry.AmpleLimit.exists_isAmple_pullback_map_of_isLimit_of_qcqs D C
      (nonempty_isLimit_cone S hc f).some i N hA
  refine ⟨S j.unop, fg_finsetStages ∅ _, D.obj j, pullback.snd f (specHom S j.unop),
    pullback.fst f _, C.π.app j, D.map v ≫ u, IsPullback.of_hasPullback _ _,
    isPullback_leg S f j.unop, ?_, ?_⟩
  · rw [← Category.assoc, C.w v]
    exact hu
  · exact (hN.pullback (D.map v)).isAmple_of_iso (hM.pullback (D.map v ≫ u))
      ((pullbackComp (D.map v) u).app M) hv

end AlgebraicGeometry.SubalgebraStages
