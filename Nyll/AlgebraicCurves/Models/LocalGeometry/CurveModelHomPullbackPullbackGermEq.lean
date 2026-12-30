/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.AlgebraicCurves.Models.Construction.WithFieldIdentification

/-! # The model of an iterated base change -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AlgebraicCurve.CurveModel

private theorem samePullbackGerm {X Y : Scheme.{0}} [IsIntegral Y]
    {f g : Y ⟶ X} (eq : f = g) (U : X.Opens)
    [Nonempty (Scheme.Opens.toScheme (f ⁻¹ᵁ U))]
    [Nonempty (Scheme.Opens.toScheme (g ⁻¹ᵁ U))] (t : Γ(X, U)) :
    Y.germToFunctionField (f ⁻¹ᵁ U) (f.app U t) =
      Y.germToFunctionField (g ⁻¹ᵁ U) (g.app U t) := by
  subst g
  rfl

theorem exists_curveModel_hom_pullback_pullback_germ_eq_of_ringEquiv_functionField
    {R₀ : Type} [CommRing R₀] {X : Scheme.{0}} (πX : X ⟶ Spec (CommRingCat.of R₀))
    [IsProper πX] [SmoothOfRelativeDimension 1 πX] [GeometricallyIntegral πX]
    {O : Type} [CommRing O] (j : R₀ →+* O) (k : Type) [Field k] [IsAlgClosed k] (i : O →+* k)
    (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R₀))
    (hs : Spec.map (CommRingCat.ofHom i) ≫ Spec.map (CommRingCat.ofHom j) = s)
    [AlgebraicGeometry.IsIntegral ↑(pullback πX s)]
    {L : Type} [Field L] [Algebra k L] (eL : L ≃+* ↥((pullback πX s).functionField))
    (heL : ∀ z : k, eL (algebraMap k L z) = baseToFunctionField (pullback.snd πX s) z) :
    ∃ (𝔐 : AlgebraicCurve.CurveModel k L)
      (e : 𝔐.C ⟶ pullback (pullback.snd πX (Spec.map (CommRingCat.ofHom j))) (Spec.map
        (CommRingCat.ofHom i)))
      (_ : IsIso e),
      e ≫ pullback.snd (pullback.snd πX (Spec.map (CommRingCat.ofHom j))) (Spec.map
        (CommRingCat.ofHom i)) = 𝔐.toBase ∧
      ∀ (U : X.Opens) [Nonempty (Scheme.Opens.toScheme U)]
        [Nonempty (Scheme.Opens.toScheme ((pullback.fst πX s) ⁻¹ᵁ U))]
        [Nonempty (Scheme.Opens.toScheme ((e ≫ pullback.fst (pullback.snd πX (Spec.map
          (CommRingCat.ofHom j))) (Spec.map (CommRingCat.ofHom i)) ≫
          pullback.fst πX (Spec.map (CommRingCat.ofHom j))) ⁻¹ᵁ U))]
        (t : Γ(X, U)),
        𝔐.ffEquiv.symm (𝔐.C.germToFunctionField
          ((e ≫ pullback.fst (pullback.snd πX (Spec.map (CommRingCat.ofHom j))) (Spec.map
            (CommRingCat.ofHom i)) ≫
            pullback.fst πX (Spec.map (CommRingCat.ofHom j))) ⁻¹ᵁ U)
          (((e ≫ pullback.fst (pullback.snd πX (Spec.map (CommRingCat.ofHom j))) (Spec.map
            (CommRingCat.ofHom i)) ≫
            pullback.fst πX (Spec.map (CommRingCat.ofHom j))).app U).hom t)) =
        eL.symm ((pullback πX s).germToFunctionField ((pullback.fst πX s) ⁻¹ᵁ U) (((pullback.fst πX
          s).app U).hom t)) := by
  subst s
  let a := Spec.map (CommRingCat.ofHom j)
  let b := Spec.map (CommRingCat.ofHom i)
  let M := withFieldIdentification (pullback.snd πX (b ≫ a)) eL heL
  refine ⟨M, (pullbackLeftPullbackSndIso πX a b).inv, (pullbackLeftPullbackSndIso πX a b).isIso_inv,
    pullbackLeftPullbackSndIso_inv_snd_snd πX a b, ?_⟩
  intro U _ hg hf t
  exact congrArg eL.symm (@samePullbackGerm _ _ _ _ _
    (pullbackLeftPullbackSndIso_inv_fst πX a b) U hf hg t)

end AlgebraicCurve.CurveModel
