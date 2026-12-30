/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.AlgebraicGeometry.Spec
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic.Ext
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.JacobianVarieties.Picard.AlgebraicEquivalence.AlgebraicEquivalenceBaseChange
public import Nyll.JacobianVarieties.Picard.AlgebraicEquivalence.AlgebraicEquivalenceTensorPow
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowerIsomorphisms
public import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.IsPullbackBaseChangeSnd

/-! # Algebraic equivalence on closed fibres -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve

namespace AlgebraicGeometry.RelPicard

/-- Test a point of a DVR against its generic and special maps. -/
theorem factorDVRPoint {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {k : Type u} [Field k] (r : O →+* k) (onto : Function.Surjective r)
    (F : Type u) [Field F] [Algebra O F] [IsFractionRing O F]
    {K : Type u} [Field K] (s : Spec (.of K) ⟶ Spec (.of O)) :
    (∃ a : Spec (.of K) ⟶ Spec (.of k), s = a ≫ Spec.map (CommRingCat.ofHom r)) ∨
    (∃ b : Spec (.of K) ⟶ Spec (.of F), s = b ≫ Spec.map (CommRingCat.ofHom (algebraMap O F))) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective s
  by_cases inj : Function.Injective φ.hom
  · right
    let b : F →+* K := IsFractionRing.lift inj
    refine ⟨Spec.map (CommRingCat.ofHom b), ?_⟩
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext
      (fun z => (IsFractionRing.lift_algebraMap (K := F) inj z).symm)))
  · left
    have nonzero := mt (RingHom.injective_iff_ker_eq_bot φ.hom).mpr inj
    have maximal := Ideal.IsPrime.isMaximal (RingHom.ker_isPrime φ.hom) nonzero
    have le : RingHom.ker r ≤ RingHom.ker φ.hom :=
      le_of_eq ((IsLocalRing.ker_eq_maximalIdeal r onto).trans
        (IsLocalRing.eq_maximalIdeal maximal).symm)
    let E := RingHom.liftOfSurjective (C := K) r onto
    let a := E ⟨φ.hom, le⟩
    have ha : a.comp r = φ.hom := congrArg Subtype.val (E.symm_apply_apply ⟨φ.hom, le⟩)
    refine ⟨Spec.map (CommRingCat.ofHom a), ?_⟩
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ha, CommRingCat.ofHom_hom]

/-- A Cartesian comparison identifies algebraic equivalence on every further field fibre. -/
theorem IsAlgEquivZero.overFactor {B B' X X' : Scheme.{u}}
    {x : X ⟶ B} {t : B' ⟶ B} {y : X' ⟶ B'} {g : X' ⟶ X}
    (sq : IsPullback g y x t) {k : Type u} [Field k] (s : Spec (.of k) ⟶ B') {N : X.Modules}
    (h : IsAlgEquivZero (pullback.snd y s) ((Scheme.Modules.pullback (pullback.fst y s)).obj
      ((Scheme.Modules.pullback g).obj N))) :
    IsAlgEquivZero (pullback.snd x (s ≫ t)) ((Scheme.Modules.pullback (pullback.fst x (s ≫ t))).obj
      N) := by
  obtain ⟨e, over, _, cmp⟩ := Scheme.Modules.exists_iso_pullback_of_isPullback x y g t sq s
  exact (h.pullback e.hom over).of_iso (cmp N).some.symm

theorem
fibrewiseAlgEquivZero_of_isAlgEquivZero_pullback_closedFibre_of_pullbackAlong_iso_tensorPow_poincare
    {A : Type u} [CommRing A] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of A))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of A))) c)
    (D : RelativePic0Designation A c) (hrep : Nonempty (RepresentsRelSubPic c ε (algEquivZeroCut c
      ε) D))
    (k : Type u) [Field k] [Algebra A k]
    (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ρO : A →+* O)
    (toκ : O →+* k) (htoκ : toκ.comp ρO = algebraMap A k) (htoκs : Function.Surjective toκ)
    (bc : pullback c (specMap A k) ⟶ pullback c (Spec.map (CommRingCat.ofHom ρO)))
    (hbc₁ : bc ≫ pullback.fst _ _ = pullback.fst _ _)
    (hbc₂ : bc ≫ pullback.snd _ _ = pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom toκ))
    (T' : Type u) [Field T'] [Algebra O T'] [IsFractionRing O T']
    (y : SchemeHomOver (Spec.map (CommRingCat.ofHom ((algebraMap O T').comp ρO))) D.toBase) (n : ℕ)
    (M : RigidifiedLineBundle c ε (Spec.map (CommRingCat.ofHom ρO)))
    (hclosed : IsAlgEquivZero (pullback.snd c (specMap A k)) ((Scheme.Modules.pullback bc).obj M.L))
    (hgen : Nonempty ((M.pullbackAlong
        (⟨Spec.map (CommRingCat.ofHom (algebraMap O T')),
          by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]⟩ :
          SchemeHomOver (Spec.map (CommRingCat.ofHom ((algebraMap O T').comp ρO))) (Spec.map
            (CommRingCat.ofHom ρO)))).L ≅
      (hrep.some.poincare.pullbackAlong y).L.tensorPow n)) :
    FibrewiseAlgEquivZero M := by
  let t := Spec.map (CommRingCat.ofHom ρO)
  intro K _ _ s
  rcases factorDVRPoint toκ htoκs T' s with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · let j : SchemeHomOver (specMap A k) t :=
      ⟨Spec.map (CommRingCat.ofHom toκ), by
        change Spec.map _ ≫ Spec.map _ = Spec.map _
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, htoκ]⟩
    have eq : bc = baseChangeSnd c j := by
      apply pullback.hom_ext
      · exact hbc₁.trans (baseChangeSnd_over_curve c j).symm
      · exact hbc₂.trans (baseChangeSnd_over_test c j).symm
    rw [eq] at hclosed
    exact IsAlgEquivZero.overFactor (N := M.L) (isPullback_baseChangeSnd c j) a
      (hclosed.changeGroundPoint a)
  · let j : SchemeHomOver (Spec.map (CommRingCat.ofHom ((algebraMap O T').comp ρO))) t :=
      ⟨Spec.map (CommRingCat.ofHom (algebraMap O T')),
        by dsimp only [t]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]⟩
    have zero : FibrewiseAlgEquivZero hrep.some.poincare := hrep.some.poincare_mem
    have fibre := zero.pullback y K b
    refine IsAlgEquivZero.overFactor (N := M.L) (isPullback_baseChangeSnd c j) b ?_
    exact (fibre.tensorPow n).of_iso
      ((Scheme.Modules.nonempty_pullback_tensorPow_iso _ _ n).some.symm ≪≫
        (Scheme.Modules.pullback _).mapIso hgen.some.symm)

end AlgebraicGeometry.RelPicard
