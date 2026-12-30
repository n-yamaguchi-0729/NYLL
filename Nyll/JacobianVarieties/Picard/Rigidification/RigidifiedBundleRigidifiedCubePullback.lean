/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Util.WithWeakNamespace
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationRosati
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.Product
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationLocIsoOnBaseFacesPullbackCubeIff

/-! Pullback of rigidified bundles on the relative cube. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.RelPicard

open GoodReductionJacobian Polarisation

namespace RigidifiedLineBundle

theorem exists_rigidified_cube_pullback_of_isPullback
    {S₁ : Type} [CommRing S₁] {A₁ : Scheme.{0}}
    {f₁ : A₁ ⟶ Spec (CommRingCat.of S₁)} (L₁ : RelativeGroupLaw S₁ f₁)
    {S : Type} [CommRing S] (φ : S₁ →+* S) {A : Scheme.{0}}
    {f : A ⟶ Spec (CommRingCat.of S)} (L : RelativeGroupLaw S f)
    (a : A ⟶ A₁) (ha : IsPullback a f f₁ (Spec.map (CommRingCat.ofHom φ)))
    (hLa : ∀ (T : Scheme.{0}) (t : T ⟶ Spec (CommRingCat.of S)) (P Q : SchemeHomOver t f),
      (L.mul t P Q).val ≫ a = (L₁.mul (t ≫ Spec.map (CommRingCat.ofHom φ))
        ⟨P.val ≫ a, by rw [Category.assoc, ha.w, ← Category.assoc, P.property]⟩
        ⟨Q.val ≫ a, by rw [Category.assoc, ha.w, ← Category.assoc, Q.property]⟩).val)
    (M₁ : RigidifiedLineBundle (prodStr f₁ f₁)
      ((L₁.prod L₁).one (𝟙 (Spec (CommRingCat.of S₁)))) f₁) :
    ∃ M : RigidifiedLineBundle (prodStr f f) ((L.prod L).one (𝟙 (Spec (CommRingCat.of S)))) f,
      M.L = (Scheme.Modules.pullback (Cube.aaa φ a ha)).obj M₁.L := by
  refine ⟨M₁.pullbackSquare (Cube.aaa φ a ha) a ?_, rfl⟩
  have neutral := Cube.unit L₁ φ L a ha hLa a ha.w
  have source := L.one_natural (𝟙 _) f f (Category.comp_id f)
  have target := L₁.one_natural (𝟙 _) f₁ f₁ (Category.comp_id f₁)
  have w : f ≫ (L.one (𝟙 _)).val ≫ a = a ≫ f₁ ≫ (L₁.one (𝟙 _)).val := by
    rw [← Category.assoc]
    exact (congrArg (· ≫ a) (congrArg Subtype.val source)).trans
      (neutral.trans (congrArg (a ≫ ·) (congrArg Subtype.val target).symm))
  apply Cube.coordinates φ a ha
  · simp only [rigSection, RelativeGroupLaw.prod_one, prodPairPt_coe,
      pullback.lift_fst_assoc, pullback.lift_fst, Category.assoc, w]
  · simp only [rigSection, RelativeGroupLaw.prod_one, prodPairPt_coe,
      pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.lift_snd, Category.assoc, w]
  · simp only [rigSection, pullback.lift_snd_assoc, pullback.lift_snd,
      Category.id_comp, Category.comp_id]

end RigidifiedLineBundle

end AlgebraicGeometry.RelPicard
