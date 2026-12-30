/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Points.PointPlaceImmersionGermCriterion

/-! # The base-change case of the closed-immersion criterion -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

namespace AlgebraicCurve.CurveModel

theorem eq_pointEquivPlace_of_germ_nonunit_of_baseChange
    {R₀ : Type u} [CommRing R₀] {K : Type u} [Field K] [IsAlgClosed K] (toK : R₀ →+* K)
    {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of R₀))
    {B : Type u} [CommRing B] (ι : Spec (CommRingCat.of B) ⟶ Y) [IsOpenImmersion ι]
    {L : Type v} [Field L] [Algebra K L] (N : CurveModel K L)
    (e : N.C ⟶ pullback g (Spec.map (CommRingCat.ofHom toK))) [IsIso e]
    (he : e ≫ pullback.snd _ _ = N.toBase)
    [Nonempty (Scheme.Opens.toScheme ((e ≫ pullback.fst _ _) ⁻¹ᵁ (ι ''ᵁ ⊤)))]
    (z : {q : Spec (CommRingCat.of K) ⟶ N.C // q ≫ N.toBase = 𝟙 _}) (β : B →+* K)
    (hz : z.val ≫ e ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom β) ≫ ι)
    (Q : Place K L)
    (hQ : ∀ b : B, N.ffEquiv.symm (N.C.germToFunctionField ((e ≫ pullback.fst _ _) ⁻¹ᵁ (ι ''ᵁ ⊤))
        (((e ≫ pullback.fst _ _).app (ι ''ᵁ ⊤)).hom ((ι.appIso ⊤).inv ((Scheme.ΓSpecIso
          (CommRingCat.of B)).inv b)))) -
      algebraMap K L (β b) ∈ Q.toValuationSubring.nonunits) :
    Q = N.pointEquivPlace z :=
  eq_pointEquivPlace_of_germ_nonunit_of_isClosedImmersion toK g ι N e he
    (e ≫ pullback.fst g (Spec.map (CommRingCat.ofHom toK))) rfl z β hz Q hQ

end AlgebraicCurve.CurveModel
