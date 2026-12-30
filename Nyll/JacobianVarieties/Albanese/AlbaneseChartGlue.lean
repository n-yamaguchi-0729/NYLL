/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Albanese.SeparableAlbaneseChartGlue
public import Nyll.JacobianVarieties.Albanese.DivisorPicardSums
public import Nyll.JacobianVarieties.Picard.Cohomology.SeparableChartSections
public import Nyll.JacobianVarieties.Albanese.SeparableDivisorCharts
public import Nyll.SchemeTheory.Morphisms.SectionRigidity

/-! # Gluing Albanese maps from divisor charts -/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard
open AlgebraicGeometry.SmoothProperCurve NeronModelInfra GoodReductionJacobian

namespace JacobianVarieties.Albanese

/-- The sums of the actual effective divisors glue to a morphism on the Picard
scheme. Its value is computed by the same universal degree-`r` divisor on every
reduced finite-type family whose twist is the indicated Poincare pullback. -/
theorem exists_divisorSum_glue
    {K : Type u} [Field K] [IsAlgClosed K] {C B : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of K)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) c)
    {P : RelativePic0Designation K c} [LocallyOfFiniteType P.toBase] [IsReduced P.P]
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) P)
    {b : B ⟶ Spec (CommRingCat.of K)} [Smooth b] [IsProper b]
    [GeometricallyIntegral b] (G : RelativeGroupLaw K b) (q : SchemeHomOver c b) :
    ∃ (r : ℕ) (_ : 0 < r) (Y : Scheme.{u}) (y : Y ⟶ Spec (CommRingCat.of K))
      (U : RelEffCartierDiv c r y) (hU : U.IsUniversal)
      (σ : finFibrePow c r ⟶ Y) (hσ : σ ≫ y = finFibrePow.toBase c r)
      (sum : SchemeHomOver y b) (ψ : SchemeHomOver P.toBase b),
      U.I.comap (mapOnProdOver c σ hσ) = fibrePowOver.tautIdeal c r ∧
      σ ≫ sum.val = (G.finiteSumMap c q r).val ∧
      ∀ (T : Scheme.{u}) (t : T ⟶ Spec (CommRingCat.of K))
        [LocallyOfFiniteType t] [IsReduced T] (D : RelEffCartierDiv c r t)
        (a : SchemeHomOver t P.toBase),
        Nonempty (D.twistModule c ε ≅ (h.poincare.pullbackAlong a).L) →
          a.val ≫ ψ.val = hU.lift D ≫ sum.val := by
  -- A K-embedding back into the closed field splits the extension carrying the charts.
  obtain ⟨L, _, _, _, _, n, g, r, bound, γ, charts⟩ :=
    exists_finite_separable_hasChartSections_of_field K c ε
  let j : L →ₐ[K] K := IsAlgClosed.lift
  let : Algebra L K := j.toRingHom.toAlgebra
  have split : specMap L K ≫ specMap K L = 𝟙 _ := by
    have hj : (algebraMap L K).comp (algebraMap K L) = RingHom.id K := by
      apply RingHom.ext
      intro x
      exact (j.commutes x).trans (Algebra.algebraMap_self_apply x)
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hj, CommRingCat.ofHom_id, Spec.map_id]
  let a : pullback (SmoothProperCurve.baseChange K c L) (specMap L K) ≅ C :=
    pullbackLeftPullbackSndIso c (specMap K L) (specMap L K) ≪≫
      pullback.congrHom rfl split ≪≫ asIso (pullback.fst c (𝟙 _))
  have overBase : a.hom ≫ c =
    SmoothProperCurve.baseChange L (SmoothProperCurve.baseChange K c L) K := by
    simp only [a, Iso.trans_hom, asIso_hom, Category.assoc,
      pullback.condition, Category.comp_id, pullback.congrHom_hom,
      pullback.lift_snd, pullbackLeftPullbackSndIso_hom_snd]
  have valid := HasChartSections.of_iso a overBase _ (charts.baseChange _ _ K)
  obtain ⟨V, cover, divisors⟩ := divisorChartsOfSections c ε n g r bound _ valid h
  obtain ⟨Y, y, U, universal, σ, overChart, sum, ψ, ideal, value, _, evaluate⟩ :=
    glueDivisorCharts c ε h G q V cover divisors
  exact ⟨r, by omega, Y, y, U, universal, σ, overChart, sum, ψ, ideal, value, evaluate⟩

end JacobianVarieties.Albanese
