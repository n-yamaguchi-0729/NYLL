/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.Poincare.PoincarePointDifferencePullback
public import Nyll.JacobianVarieties.Picard.AlgebraicEquivalence.AlgebraicEquivalenceFoldrOfPoint
public import Nyll.JacobianVarieties.Picard.AlgebraicEquivalence.FibrewiseAlgebraicEquivalenceOfInvertibleNormCurveChange

/-! # Pullback of degree-zero sums of points -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

open AlgebraicGeometry.SmoothProperCurve

namespace AlgebraicGeometry.RelPicard

open Scheme.Modules.TwistComparison
open JacobianVarieties.Picard.Proofs.BalancedPointFold.RTwist (twistStep isInvertible_foldrTwist)
open JacobianVarieties.Picard.Proofs.LocalPointClass.Ws50OfptClassify
  (mark chart chartIdeal fibreCheck)
open NormChange

/-- Compare arbitrary signed products directly, including the case of no marks. -/
theorem comparePointProduct {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type v}
    (I : ι → Y.IdealSheafData) (J : ι → X.IdealSheafData)
    (inv : ∀ i, (I i).IsInvertible) (inv' : ∀ i, (J i).IsInvertible)
    (w : ∀ i, (I i).comap f = J i) (a b : ι → ℕ) (l : List ι) :
    Nonempty ((Scheme.Modules.pullback f).obj (l.foldr (twistStep I a b) (𝟙_ Y.Modules)) ≅
      l.foldr (twistStep J a b) (𝟙_ X.Modules)) := by
  refine foldCorrespond f l (twistStep I a b) (twistStep J a b)
    (A := 𝟙_ Y.Modules) (B := 𝟙_ X.Modules) ⟨Scheme.Modules.pullbackTensorUnitObjIso _⟩ ?_
  intro i L M tail
  have cmp (n : ℕ) := both f ((inv i).pow n) ((inv' i).pow n)
    ((Stacks.IdealSheaf.comap_pow (I i) f n).trans (congrArg (· ^ n) (w i)))
  exact pair f (cmp (a i)).1 (pair f (cmp (b i)).2 tail)

theorem pointProductFibre {R : Type u} [CommRing R] {Y T : Scheme.{u}}
    (y : Y ⟶ Spec (.of R)) [IsProper y] [SmoothOfRelativeDimension 1 y]
    (t : T ⟶ Spec (.of R)) {k : Type u} [Field k] [IsAlgClosed k] (r : Spec (.of k) ⟶ T)
    (integral : GeometricallyIntegral (pullback.snd y (r ≫ t)))
    {n : ℕ} (s : Fin n → SchemeHomOver t y) (pos neg : Fin n → ℕ)
    (deg : (∑ i, ((pos i : ℤ) - neg i)) = 0) :
    IsAlgEquivZero (fibreAt y t r) ((Scheme.Modules.pullback (pullback.fst
      (pullback.snd y t) r)).obj
      ((List.finRange n).foldr (twistStep (fun i => (RelEffCartierDiv.ofPoint y
        (s i).val (s i).property).I) pos neg) (𝟙_ (pullback y t).Modules))) := by
  let a := pullback.snd y (r ≫ t)
  have : SmoothOfRelativeDimension 1 a := SmoothOfRelativeDimension.pullback_snd 1 y _
  let z (i : Fin n) := mark y t r (s i)
  let D (i : Fin n) := RelEffCartierDiv.ofPoint y (s i).val (s i).property
  let E (i : Fin n) := RelEffCartierDiv.ofPoint a (z i).val (z i).property
  obtain ⟨e⟩ := comparePointProduct (chart y t r) (fun i => (D i).I) (fun i => (E i).I)
    (fun i => (D i).isInvertible_I) (fun i => (E i).isInvertible_I)
    (fun i => chartIdeal y t r (s i)) pos neg (List.finRange n)
  have zero := isAlgEquivZero_foldr_ofPoint_of_sum_filter_eq_zero a
    (fun i => (z i).val) (fun i => (z i).property) (fun _ => True) pos neg
    (by rw [Finset.filter_true_of_mem (fun _ _ => trivial)]; exact deg)
  apply fibreCheck
  apply IsAlgEquivZero.of_fst_pullback_iso ((Scheme.Modules.pullbackComp _ _).app _ ≪≫ e)
  exact zero.pullback (toProdSpec a) (pullback.lift_snd _ _ _)

namespace RepresentsRelSubPic

theorem
 exists_schemeHomOver_poincare_pullbackAlong_iso_rigidify_pullback_foldr_ofPoint_of_sum_eq_zero
    {R₀ R B : Type u} [CommRing R₀] [CommRing R] [CommRing B] (φ : R₀ →+* R) (ρ : R →+* B)
    {X : Scheme.{u}} {c : X ⟶ Spec (CommRingCat.of R)}
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    {D : RelativePic0Designation R c} (hD : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R₀)) [IsProper y] [SmoothOfRelativeDimension 1 y]
    (hgi : ∀ (k : Type u) [Field k] [IsAlgClosed k] (u : Spec (CommRingCat.of k) ⟶ Spec
      (CommRingCat.of R₀)),
      GeometricallyIntegral (pullback.snd y u))
    (f : X ⟶ Y) (_hf : f ≫ y = c ≫ Spec.map (CommRingCat.ofHom φ))
    (fB : pullback c (Spec.map (CommRingCat.ofHom ρ)) ⟶ pullback y (Spec.map (CommRingCat.ofHom
      (ρ.comp φ))))
    (_hfB₁ : fB ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f)
    (hfB₂ : fB ≫ pullback.snd _ _ = pullback.snd _ _)
    {n : ℕ} (s : Fin n → SchemeHomOver (Spec.map (CommRingCat.ofHom (ρ.comp φ))) y)
    (pos neg : Fin n → ℕ) (hdeg : (∑ i, ((pos i : ℤ) - (neg i : ℤ))) = 0) :
    ∃ a : SchemeHomOver (Spec.map (CommRingCat.ofHom ρ)) D.toBase,
      Nonempty ((hD.poincare.pullbackAlong a).L ≅
        Scheme.Modules.rigidify (rigSection c (Spec.map (CommRingCat.ofHom ρ)) ε) (pullback.snd c
          (Spec.map (CommRingCat.ofHom ρ)))
          ((Scheme.Modules.pullback fB).obj
            ((List.finRange n).foldr
              (fun i N => ((RelEffCartierDiv.ofPoint y (s i).val (s i).property).I ^
                (pos i)).invModule ⊗
                ((RelEffCartierDiv.ofPoint y (s i).val (s i).property).I ^ (neg i)).module ⊗ N)
              (𝟙_ (pullback y (Spec.map (CommRingCat.ofHom (ρ.comp φ)))).Modules)))) := by
  let t := Spec.map (CommRingCat.ofHom ρ)
  let u := Spec.map (CommRingCat.ofHom (ρ.comp φ))
  let D (i : Fin n) := RelEffCartierDiv.ofPoint y (s i).val (s i).property
  let I (i : Fin n) := (D i).I
  let L := (List.finRange n).foldr (twistStep I pos neg) (𝟙_ (pullback y u).Modules)
  have line : Scheme.Modules.IsInvertible L :=
    isInvertible_foldrTwist I pos neg (fun i => (D i).isInvertible_I) _
      (Scheme.Modules.IsInvertible.unit _)
  let M : RigidifiedLineBundle c ε t :=
    RigidifiedLineBundle.ofInvertible (ε := ε) _ (line.pullback fB)
  suffices ok : FibrewiseAlgEquivZero M from ⟨hD.classify t M ok, hD.classify_spec t M ok⟩
  intro k _ _ r
  obtain ⟨e⟩ := nonempty_pullback_fst_ofInvertible_iso (ε := ε) _ (line.pullback fB) r
  have zero := pointProductFibre y u r (hgi k _) s pos neg hdeg
  exact (zero.pullback _ (mapT_snd _ _ r fB hfB₂)).of_iso
    (Stacks.Cech.pullbackSquareIso _ _ _ _ (cartesian _ _ r fB hfB₂).w.symm L ≪≫ e.symm)

end RepresentsRelSubPic

end AlgebraicGeometry.RelPicard
