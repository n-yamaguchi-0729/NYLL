/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.KummerChartGluing
public import Nyll.SchemeTheory.Gluing.RelativePullbackRecovery

/-! # Base change of the glued Kummer cover -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace EtaleFundamentalGroups.Kummer.AffineKummerChartData

universe u

variable {X T L : Scheme.{u}} [X.IsSeparated] {n : ℕ} (D : AffineKummerChartData X n)

/-- Two structural morphisms glued from the same frames on successive bases
agree by an isomorphism over the last base after the actual scheme pullback. -/
theorem nonempty_gluedBaseChangeIso (ψ : T ⟶ X) (ρ : L ⟶ T) (χ : L ⟶ X) (hχ : χ = ρ ≫ ψ)
    (qψ : (D.gluingData ψ).glued ⟶ T)
    (hqψ : ∀ i : D.cover.I₀,
      (D.gluingData ψ).ι i ≫ qψ = ((Over.pullback ψ).obj (D.chart i)).hom)
    (qχ : (D.gluingData χ).glued ⟶ L)
    (hqχ : ∀ i : D.cover.I₀,
      (D.gluingData χ).ι i ≫ qχ = ((Over.pullback χ).obj (D.chart i)).hom) :
    Nonempty ((Over.pullback ρ).obj (Over.mk qψ) ≅ Over.mk qχ) := by
  let G := D.gluingData χ
  let F := Over.pullback χ
  let Z : Over L := Over.mk qχ
  let coverMap (i : D.cover.I₀) : F.obj (D.chart i) ⟶ Z := Over.homMk (G.ι i) (hqχ i)
  let : ∀ i : D.cover.I₀, IsOpenImmersion (coverMap i).left := fun i ↦ G.ι_isOpenImmersion i
  have hcover (z : Z.left) : ∃ (i : D.cover.I₀) (a : (F.obj (D.chart i)).left),
      (coverMap i).left a = z := G.ι_jointly_surjective z
  have hoverlap (i j : D.cover.I₀) :
      IsPullback (F.map (D.inclusion i j)).left (F.map (D.transition i j ≫ D.inclusion j i)).left
        (coverMap i).left (coverMap j).left := by
    have hcomp : (F.map (D.transition i j ≫ D.inclusion j i)).left = G.t i j ≫ G.f j i :=
      congrArg (fun m ↦ (Over.forget L).map m) (F.map_comp (D.transition i j) (D.inclusion j i))
    have hG : IsPullback (F.map (D.inclusion i j)).left (G.t i j ≫ G.f j i)
        (coverMap i).left (coverMap j).left := IsPullback.of_isLimit (G.vPullbackConeIsLimit i j)
    exact (congrArg (fun f ↦ IsPullback (F.map (D.inclusion i j)).left f
      (coverMap i).left (coverMap j).left) hcomp).mpr hG
  exact Scheme.Cover.exists_relativePullbackGlue_recovery_iso
    D.cover D.chart D.pair D.inclusion D.projection D.otherProjection
    D.isPullback_pair D.transition D.transition_structure ψ
    (D.pullback_transition_diagonal ψ) (D.pullback_nativeTripleTransition_cycle ψ)
    qψ hqψ ρ χ hχ Z coverMap hcover hoverlap

end EtaleFundamentalGroups.Kummer.AffineKummerChartData
