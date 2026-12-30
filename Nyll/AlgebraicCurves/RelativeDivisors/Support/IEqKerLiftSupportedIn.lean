/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivSum
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.RelativeSectionTwist
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.ChartSections
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.Comp

/-! # Divisors from split finite étale multisections -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Stacks.Morphisms

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

private theorem splitDegree {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Module.FaithfullyFlat R A] [Algebra R B] [Module.Finite R B]
    [Algebra.Etale R B] {d : ℕ} (e : TensorProduct R A B ≃ₐ[A] (Fin d → A)) :
    IsFiniteLocallyFreeOfRank (Spec.map (CommRingCat.ofHom (algebraMap R B))) d := by
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R B))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap R B))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  apply (isFiniteLocallyFreeOfRank_iff_forall_finrank_eq _ d).mpr
  intro t
  erw [Scheme.Hom.finrank_SpecMap_algebraMap R B]
  obtain ⟨p, rfl⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := R) (B := A) t
  refine (Module.rankAtStalk_baseChange (R := R) (M := B) p).symm.trans ?_
  refine (congrFun (Module.rankAtStalk_eq_of_equiv e.toLinearEquiv) p).trans ?_
  have : Nontrivial A := (Ideal.Quotient.mk_surjective (I := p.asIdeal)).nontrivial
  rw [Module.rankAtStalk_pi]
  simp only [Module.rankAtStalk_self, Pi.one_apply, finsum_eq_sum_of_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, mul_one]

theorem exists_I_eq_ker_lift_and_supportedIn_of_finite_etale
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsSeparated c]
    (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    (A : Type u) [CommRing A] [Algebra R A] [Module.Finite R A] [Module.FaithfullyFlat R A]
    (B : Type u) [CommRing B] [Algebra R B] [Module.Finite R B] [Algebra.Etale R B]
    (d : ℕ) (φ : TensorProduct R A B ≃ₐ[A] (Fin d → A))
    (z : Spec (CommRingCat.of B) ⟶ C) [IsClosedImmersion z]
    (hz : z ≫ c = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (hzU : Set.range z.base ⊆ (U : Set C)) :
    ∃ Z : RelEffCartierDiv c d (𝟙 (Spec (CommRingCat.of R))),
      Z.I = (pullback.lift z (Spec.map (CommRingCat.ofHom (algebraMap R B)))
        (by rw [Category.comp_id]; exact hz)).ker ∧ Z.SupportedIn U := by
  let p := Spec.map (CommRingCat.ofHom (algebraMap R B))
  let j := pullback.lift z p (show z ≫ c = p ≫ 𝟙 _ from hz.trans (Category.comp_id p).symm)
  have fst : j ≫ pullback.fst c (𝟙 _) = z := pullback.lift_fst _ _ _
  have : IsClosedImmersion (j ≫ pullback.fst c (𝟙 _)) := by
    rw [fst]
    infer_instance
  have : IsClosedImmersion j := IsClosedImmersion.of_comp j (pullback.fst c (𝟙 _))
  have rank : IsFiniteLocallyFreeOfRank (j.ker.subschemeι ≫ pullback.snd c (𝟙 _)) d := by
    have : IsFiniteLocallyFreeOfRank p d := splitDegree φ
    have : IsFiniteLocallyFreeOfRank (inv j.toImage) 1 := isFiniteLocallyFreeOfRank_one_of_isIso _
    have proj : j.ker.subschemeι ≫ pullback.snd c (𝟙 _) = inv j.toImage ≫ p := by
      change j.imageι ≫ _ = _
      rw [IsIso.eq_inv_comp, ← Category.assoc, j.toImage_imageι]
      exact pullback.lift_snd _ _ _
    rw [proj]
    simpa only [one_mul] using isFiniteLocallyFreeOfRank_comp (inv j.toImage) p 1 d
  refine ⟨ofFiniteLocallyFreeOfRank c _ j.ker d rank, rfl, ?_⟩
  intro y hy
  change y ∈ (j.ker.support : Set _) at hy
  rw [Scheme.Hom.support_ker, j.isClosedEmbedding.isClosed_range.closure_eq] at hy
  obtain ⟨b, rfl⟩ := hy
  exact hzU ⟨b, congrArg (fun a : Spec (CommRingCat.of B) ⟶ C => a b) fst.symm⟩

end AlgebraicGeometry.RelEffCartierDiv
