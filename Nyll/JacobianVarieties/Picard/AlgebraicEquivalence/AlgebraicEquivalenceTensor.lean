/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal

/-! # Normalizing a family by a fixed tensor factor -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra

namespace AlgebraicGeometry.RelPicard

/-- Specialize both factors in one step, keeping the second factor fixed on the curve. -/
private noncomputable def specializeTwist {C T Y : Scheme.{u}} {K : Type u} [Field K]
    {c : C ⟶ Spec (.of K)} {t : T ⟶ Spec (.of K)} (v : SchemeHomOver (𝟙 _) t)
    {q : pullback c t ⟶ Y} {f : C ⟶ Y}
    (sq : baseChangeSnd c v ≫ q = pullback.fst c (𝟙 _) ≫ f)
    {M : Y.Modules} {N : C.Modules} (e : (Scheme.Modules.pullback f).obj M ≅ N)
    (P : C.Modules) :
    (Scheme.Modules.pullback (baseChangeSnd c v)).obj
        ((Scheme.Modules.pullback q).obj M ⊗ (Scheme.Modules.pullback (pullback.fst c t)).obj P) ≅
      (Scheme.Modules.pullback (pullback.fst c (𝟙 _))).obj (N ⊗ P) :=
  Scheme.Modules.pullbackTensorObjIso _ _ _ ≪≫
    ((Stacks.Cech.pullbackSquareIso _ _ _ _ sq M ≪≫
      (Scheme.Modules.pullback _).mapIso e) ⊗ᵢ
     ((Scheme.Modules.pullbackComp _ _).app P ≪≫
      (Scheme.Modules.pullbackCongr (baseChangeSnd_over_curve c v)).app P)) ≪≫
    (Scheme.Modules.pullbackTensorObjIso _ N P).symm

theorem isAlgEquivZero_tensor_of_pullback_baseChangeSnd_iso_of_tensor_iso_unit
    {k : Type u} [Field k] {K : Type u} [Field K]
    (κ : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
    {X V : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of k)) (hV : V ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType hV] [GeometricallyIntegral hV]
    (F : (pullback x (hV ≫ κ)).Modules) (hF : Scheme.Modules.IsInvertible F)
    (v₀ v₁ : Spec (CommRingCat.of K) ⟶ V) (hv₀ : v₀ ≫ hV = 𝟙 _) (hv₁ : v₁ ≫ hV = 𝟙 _)
    (A B P : (pullback x κ).Modules)
    (eA : (Scheme.Modules.pullback (baseChangeSnd x
      (⟨v₀, by rw [← Category.assoc, hv₀, Category.id_comp]⟩ :
        SchemeHomOver κ (hV ≫ κ)))).obj F ≅ A)
    (eB : (Scheme.Modules.pullback (baseChangeSnd x
      (⟨v₁, by rw [← Category.assoc, hv₁, Category.id_comp]⟩ :
        SchemeHomOver κ (hV ≫ κ)))).obj F ≅ B)
    (hP : Scheme.Modules.IsInvertible P) (eP : A ⊗ P ≅ 𝟙_ (pullback x κ).Modules) :
    IsAlgEquivZero (pullback.snd x κ) (B ⊗ P) := by
  let y := pullback.snd x κ
  let q := (pullbackLeftPullbackSndIso x κ hV).hom
  let liftPoint (v : SchemeHomOver (𝟙 _) hV) : SchemeHomOver κ (hV ≫ κ) :=
    ⟨v.val, by rw [← Category.assoc, v.property, Category.id_comp]⟩
  have square (v : SchemeHomOver (𝟙 _) hV) :
      baseChangeSnd y v ≫ q = pullback.fst y (𝟙 _) ≫ baseChangeSnd x (liftPoint v) := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, baseChangeSnd_over_curve,
        pullbackLeftPullbackSndIso_hom_fst, ← Category.assoc, baseChangeSnd_over_curve]
    · rw [Category.assoc, Category.assoc, baseChangeSnd_over_test,
        pullbackLeftPullbackSndIso_hom_snd, baseChangeSnd_over_test, ← Category.assoc,
        pullback.condition, Category.comp_id]
  refine ⟨V, hV, inferInstance, inferInstance, _,
    (hF.pullback q).tensor (hP.pullback (pullback.fst y hV)),
    ⟨v₀, hv₀⟩, ⟨v₁, hv₁⟩, ?_, ?_⟩
  · exact ⟨specializeTwist _ (square ⟨v₀, hv₀⟩) eA P ≪≫
      (Scheme.Modules.pullback _).mapIso eP ≪≫ Scheme.Modules.pullbackTensorUnitObjIso _⟩
  · exact ⟨specializeTwist _ (square ⟨v₁, hv₁⟩) eB P⟩

end AlgebraicGeometry.RelPicard

open _root_.PresheafOfModules.PullbackMonoidal in
attribute [-instance]
  AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap
  AlgebraicGeometry.Scheme.Modules.pullback_monoidal
  AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization'
  AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap
  AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal
  AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap
  AlgebraicGeometry.Scheme.Modules.sheafifyPullback_lifting
  pullback_monoidal
  isIso_δ
  PresheafOfModules.pushforward_laxMonoidal
  isIso_η
  PresheafOfModules.free_monoidal
  PresheafOfModules.restrictScalars_laxMonoidal
  isIso_δ_gS
  PresheafOfModules.pullback_oplaxMonoidal
  instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb
  PresheafOfModules.pullback_monoidal'
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app
