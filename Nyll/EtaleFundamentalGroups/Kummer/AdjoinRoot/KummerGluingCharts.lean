/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.KummerChartGluing

/-! # Actual affine fibres of glued Kummer covers -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits
open AlgebraicGeometry.Scheme.Cover

namespace EtaleFundamentalGroups.Kummer.AffineKummerChartData

open AlgebraicGeometry Scheme.Modules.GlueOfCocycle

variable {X T : Scheme.{u}} [X.IsSeparated] {n : ℕ} (D : AffineKummerChartData X n)

/-- Every affine point that factors through a specified frame chart sees
its actual root algebra after extension of the coefficient ring. -/
theorem exists_finiteEtale_glued_with_affineFibers
    (ψ : T ⟶ X) (hn : 0 < n) (hnUnit : IsUnit (n : Γ(X, ⊤))) :
    let G := D.gluingData ψ
    ∃ q : G.glued ⟶ T, IsFiniteEtale q ∧
      (∀ i : X, G.ι i ≫ q = ((Over.pullback ψ).obj (D.chart i)).hom) ∧
      ∀ (i : X) (B : CommRingCat.{u}) (ρ : Spec B ⟶ T)
        (f : Γ(X, D.chartOpen i) →+* B),
        ρ ≫ ψ = Spec.map (CommRingCat.ofHom f) ≫ D.cover.f i →
        let p := kummerAffineRootProjection n (f (D.radicand i))
        ∃ w : Spec (.of (AdjoinRoot (Polynomial.X ^ n - Polynomial.C (f (D.radicand i))))) ⟶
            G.glued,
          IsPullback p w ρ q := by
  intro G
  have hFinite : ∀ i : D.cover.I₀, IsFiniteEtale (D.projection i) := fun i ↦ by
    have h := hnUnit.map (rO (le_top : D.chartOpen i ≤ ⊤))
    have hi : IsUnit (n : Γ(X, D.chartOpen i)) := by simpa only [map_natCast] using h
    exact D.isFiniteEtale_projection i hn hi
  obtain ⟨q, hq, hchart⟩ :=
    @AlgebraicGeometry.FiniteEtale.exists_relativePullbackGlue_finiteEtale_cartesian
      X T D.cover D.chart D.pair D.inclusion D.projection (fun _ ↦ rfl) D.otherProjection
      D.isPullback_pair D.transition D.transition_structure ψ
      (D.pullback_transition_diagonal ψ) (D.pullback_nativeTripleTransition_cycle ψ) hFinite
  refine ⟨q, hq, fun i ↦ (hchart i).1, ?_⟩
  intro i B ρ f hρ p
  let i₀ : D.cover.I₀ := i
  let Z := Scheme.Cover.gluingChartOver D.cover i₀
  let A₀ := D.chart i
  let Y : A₀ ⟶ Z := Over.homMk (D.projection i) rfl
  let U₀ := (Over.pullback ψ).obj Z
  let V₀ := (Over.pullback ψ).obj A₀
  let y : V₀ ⟶ U₀ := (Over.pullback ψ).map Y
  let fₛ : Spec B ⟶ Z.left := Spec.map (CommRingCat.ofHom f)
  let Q := Spec (.of (AdjoinRoot (Polynomial.X ^ n - Polynomial.C (f (D.radicand i)))))
  let e : Q ⟶ A₀.left := kummerAffineRootRestriction n f (D.radicand i)
  have hρ₀ : ρ ≫ ψ = fₛ ≫ Z.hom := hρ
  let u : Spec B ⟶ U₀.left := pullback.lift fₛ ρ hρ₀.symm
  have hcoef : IsPullback p e fₛ Y.left :=
    isPullback_kummerAffineRootRestriction n f (D.radicand i : Γ(X, D.chartOpen i))
  have hw : e ≫ A₀.hom = (p ≫ ρ) ≫ ψ := by
    rw [← Over.w Y, ← Category.assoc, ← hcoef.w]
    simp only [Category.assoc, hρ₀]
  let w : Q ⟶ V₀.left :=
    pullback.lift e (p ≫ ρ) hw
  have huf : u ≫ pullback.fst Z.hom ψ = fₛ := pullback.lift_fst _ _ _
  have hus : u ≫ U₀.hom = ρ := pullback.lift_snd _ _ _
  have hwf : w ≫ pullback.fst A₀.hom ψ = e := pullback.lift_fst _ _ _
  have hws : w ≫ V₀.hom = p ≫ ρ := pullback.lift_snd _ _ _
  have hbase : IsPullback y.left (pullback.fst A₀.hom ψ) (pullback.fst Z.hom ψ) Y.left :=
    Scheme.Cover.overCoefficientPullback_isPullback ψ Y
  have hcomm : w ≫ y.left = p ≫ u := by
    apply pullback.hom_ext
    · calc
        (w ≫ y.left) ≫ pullback.fst Z.hom ψ =
            (w ≫ pullback.fst A₀.hom ψ) ≫ Y.left := by
          simp only [Category.assoc, hbase.w]
        _ = e ≫ Y.left := by rw [hwf]
        _ = p ≫ fₛ := hcoef.w.symm
        _ = (p ≫ u) ≫ pullback.fst Z.hom ψ := by rw [Category.assoc, huf]
    · change (w ≫ y.left) ≫ U₀.hom = (p ≫ u) ≫ U₀.hom
      rw [Category.assoc, Over.w y, hws, Category.assoc, hus]
  have hsquare : IsPullback (w ≫ pullback.fst A₀.hom ψ) p
      Y.left (u ≫ pullback.fst Z.hom ψ) := by
    rw [hwf, huf]
    exact hcoef.flip
  have hsmall := (IsPullback.of_right hsquare hcomm hbase.flip).flip
  have hglued : IsPullback y.left (G.ι i₀) U₀.hom q := (hchart i₀).2
  refine ⟨w ≫ G.ι i₀, ?_⟩
  simpa only [hus] using hsmall.paste_vert hglued

end EtaleFundamentalGroups.Kummer.AffineKummerChartData
