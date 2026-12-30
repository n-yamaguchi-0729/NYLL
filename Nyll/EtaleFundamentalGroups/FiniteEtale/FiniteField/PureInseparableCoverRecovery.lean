/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.PureInseparableDescent
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.FiniteFamilyModel
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.ConstantFieldCover
public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback

/-!
# Pure Inseparable Cover Recovery

Recovery on a literal coefficient chart gives recovery on the standard
pullback chart, with both structure maps fixed.
-/

@[expose] public section

noncomputable section
open CategoryTheory Limits AlgebraicGeometry
universe u
namespace EtaleFundamentalGroups

/-- Recovery on a literal coefficient chart gives recovery on the standard
pullback chart, with both structure maps fixed. -/
def constantFieldChartRecoveryIso
    (k L : Type u) [Field k] [Field L] [Algebra k L]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) (𝒰 : X.OpenCover) (i : 𝒰.I₀)
    (M : AlgebraicGeometry.FiniteEtale (𝒰.X i))
    (Z : AlgebraicGeometry.FiniteEtale
      (pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f))
    (e : (AlgebraicGeometry.FiniteEtale.pullback
      (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k L))) (𝒰.f i ≫ f))).obj M ≅
      (AlgebraicGeometry.FiniteEtale.pullback ((constantFieldOpenCover k L X f 𝒰).f i)).obj Z) :
    (AlgebraicGeometry.FiniteEtale.pullback
      (pullback.fst (𝒰.f i) (pullback.snd
        (Spec.map (CommRingCat.ofHom (algebraMap k L))) f))).obj M ≅
      (AlgebraicGeometry.FiniteEtale.pullback
        (pullback.snd (𝒰.f i) (pullback.snd
          (Spec.map (CommRingCat.ofHom (algebraMap k L))) f))).obj Z := by
  let φ : Spec (.of L) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let ψ : pullback φ f ⟶ X := pullback.snd φ f
  let u : 𝒰.X i ⟶ X := 𝒰.f i
  let uL : pullback φ (u ≫ f) ⟶ pullback φ f := (constantFieldOpenCover k L X f 𝒰).f i
  have hcart : IsPullback (pullback.snd φ (u ≫ f)) uL u ψ :=
    (coefficientBaseChange_isPullback φ f u).flip
  let c := hcart.isoPullback.symm
  have hfst : c.hom ≫ pullback.snd φ (u ≫ f) = pullback.fst u ψ :=
    hcart.isoPullback_inv_fst
  have hsnd : c.hom ≫ uL = pullback.snd u ψ := hcart.isoPullback_inv_snd
  exact (AlgebraicGeometry.FiniteEtale.finiteEtalePullbackCompObjIso c.hom
    (pullback.snd φ (u ≫ f)) (pullback.fst u ψ) hfst M).symm ≪≫
      (AlgebraicGeometry.FiniteEtale.pullback c.hom).mapIso e ≪≫
        AlgebraicGeometry.FiniteEtale.finiteEtalePullbackCompObjIso c.hom uL
          (pullback.snd u ψ) hsnd Z

/-- Restriction of the global model from topological invariance gives compatible
models on every open cover, including the affine cover. -/
theorem exists_purelyInseparable_affineCover_models
    (k L : Type u) [Field k] [Field L] [Algebra k L] [IsPurelyInseparable k L]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) (𝒰 : X.OpenCover)
    (Z : AlgebraicGeometry.FiniteEtale
      (pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)) :
    ∃ M : ∀ i : 𝒰.I₀, AlgebraicGeometry.FiniteEtale (𝒰.X i),
      ∀ i : 𝒰.I₀, Nonempty
        ((Over.pullback (pullback.fst (𝒰.f i) (pullback.snd
          (Spec.map (CommRingCat.ofHom (algebraMap k L))) f))).obj
            ((AlgebraicGeometry.FiniteEtale.forget (𝒰.X i)).obj (M i)) ≅
          (Over.pullback (pullback.snd (𝒰.f i) (pullback.snd
            (Spec.map (CommRingCat.ofHom (algebraMap k L))) f))).obj
              ((AlgebraicGeometry.FiniteEtale.forget _).obj Z)) := by
  let ψ := pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k L))) f
  let F := FiniteEtale.pullback ψ
  have : F.IsEquivalence :=
    FiniteEtale.pullback_isEquivalence_of_purelyInseparable_constant_extension k L X f
  let N := F.objPreimage Z
  let e := F.objObjPreimageIso Z
  refine ⟨fun i ↦ (FiniteEtale.pullback (𝒰.f i)).obj N, fun i ↦ ⟨?_⟩⟩
  let a := pullback.fst (𝒰.f i) ψ
  let b := pullback.snd (𝒰.f i) ψ
  exact (FiniteEtale.forget _).mapIso
    (FiniteEtale.finiteEtalePullbackCompObjIso a (𝒰.f i) (b ≫ ψ) pullback.condition N ≪≫
      (FiniteEtale.finiteEtalePullbackCompObjIso b ψ (b ≫ ψ) rfl N).symm ≪≫
      (FiniteEtale.pullback b).mapIso e)

end EtaleFundamentalGroups
