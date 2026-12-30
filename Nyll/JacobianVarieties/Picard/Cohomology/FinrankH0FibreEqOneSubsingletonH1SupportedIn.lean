/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.FinrankH0FibreEqOneSubsingletonH1
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.PullbackLineBundlePullbackIso
public import Nyll.JacobianVarieties.Picard.Cohomology.PullbackSectionTwistIso

/-! # The rank test for divisor differences supported on the smooth locus -/

public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra

namespace AlgebraicGeometry.RelPicard

theorem supportedTensorRestriction {R : Type u} [CommRing R] {C T : Scheme.{u}}
    {c : C ⟶ Spec (.of R)} [IsSeparated c] (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    {e : ℕ} (D : RelEffCartierDiv c e (𝟙 _)) (hd : D.SupportedIn U)
    (t : T ⟶ Spec (.of R)) {A : (pullback c (𝟙 (Spec (.of R)))).Modules}
    {B : (pullback c t).Modules}
    (i : (Scheme.Modules.pullback (baseChangeSnd c
      (⟨t, Category.comp_id t⟩ : SchemeHomOver t (𝟙 _)))).obj A ≅ B) :
    Nonempty ((Scheme.Modules.pullback (baseChangeSnd c
      (⟨t, Category.comp_id t⟩ : SchemeHomOver t (𝟙 _)))).obj (A ⊗ D.idealModule) ≅
      B ⊗ (D.pullbackAlong t (Category.comp_id t)).idealModule) := by
  let j := baseChangeSnd c (⟨t, Category.comp_id t⟩ : SchemeHomOver t (𝟙 _))
  have cmp : IsIso (Stacks.Divisors.pullbackIdealSheafComapMap j D.I) :=
    Scheme.IdealSheafData.IsInvertible.isIso_pullbackModuleComparison j
      (D.isInvertible_I_of_supportedIn U hd)
      ((D.pullbackAlong t (Category.comp_id t)).isInvertible_I_of_supportedIn U
        (hd.pullbackAlong _ _))
  exact ⟨Scheme.Modules.pullbackTensorObjIso j _ _ ≪≫
    (i ⊗ᵢ @asIso _ _ _ _ _ cmp)⟩

theorem finrank_H0_fibre_eq_one_of_subsingleton_H1_of_supportedIn
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of
      R))
    [IsProper c] (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (hεU : Set.range ε.val ⊆ (U : Set C))
    (r e : ℕ) (Dγ : RelEffCartierDiv c e (𝟙 (Spec (CommRingCat.of R)))) (hDγ : Dγ.SupportedIn U)
    (hχ : ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (CommRingCat.of k) ⟶ Spec
      (CommRingCat.of R))
      (𝒲 : (pullback (pullback.snd c (𝟙 (Spec (CommRingCat.of R)))) x).TwoAffineOpenCover),
      (Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
          (fibreModule c (𝟙 _) x (sectionTwist c ε (𝟙 _) r ⊗ Dγ.idealModule))).H0 : ℤ) -
        Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
          (fibreModule c (𝟙 _) x (sectionTwist c ε (𝟙 _) r ⊗ Dγ.idealModule))).H1 = 1)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (L : RigidifiedLineBundle c ε t) (hL : FibrewiseAlgEquivZero L)
    (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
    (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover)
    (h1 : Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s
      (L.L ⊗ (sectionTwist c ε t r ⊗ (Dγ.pullbackAlong t (Category.comp_id t)).idealModule)))).H1) :
    Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s
      (L.L ⊗ (sectionTwist c ε t r ⊗ (Dγ.pullbackAlong t (Category.comp_id t)).idealModule)))).H0 =
        1 := by
  let ψ : SchemeHomOver t (𝟙 _) := ⟨t, Category.comp_id t⟩
  obtain ⟨i⟩ := nonempty_pullback_sectionTwist_iso_of_range_subset R c ε U hεU ψ r
  obtain ⟨j⟩ := supportedTensorRestriction U Dγ hDγ t i
  have pos := (isInvertible_sectionIdeal_of_range_subset c ε U hεU t).pow r
  have neg := (Dγ.pullbackAlong t (Category.comp_id t)).isInvertible_I_of_supportedIn U
    (hDγ.pullbackAlong _ _)
  exact rankOneOfEulerTest (pos.isInvertible_invModule.tensor neg.isInvertible_module)
    j hχ L hL s 𝒲 h1

theorem finrank_H0_fibre_eq_one_of_subsingleton_H1_of_supportedIn_lineBundle
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of
      R))
    [IsProper c] (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (ρ e : ℕ) (E : RelEffCartierDiv c ρ (𝟙 (Spec (CommRingCat.of R)))) (hEU : E.SupportedIn U)
    (Dγ : RelEffCartierDiv c e (𝟙 (Spec (CommRingCat.of R)))) (hDγ : Dγ.SupportedIn U)
    (hχ : ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (CommRingCat.of k) ⟶ Spec
      (CommRingCat.of R))
      (𝒲 : (pullback (pullback.snd c (𝟙 (Spec (CommRingCat.of R)))) x).TwoAffineOpenCover),
      (Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
          (fibreModule c (𝟙 _) x (E.lineBundle ⊗ Dγ.idealModule))).H0 : ℤ) -
        Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
          (fibreModule c (𝟙 _) x (E.lineBundle ⊗ Dγ.idealModule))).H1 = 1)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (L : RigidifiedLineBundle c ε t) (hL : FibrewiseAlgEquivZero L)
    (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
    (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover)
    (h1 : Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s
      (L.L ⊗ ((E.pullbackAlong t (Category.comp_id t)).lineBundle ⊗ (Dγ.pullbackAlong t
        (Category.comp_id t)).idealModule)))).H1) :
    Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s
      (L.L ⊗ ((E.pullbackAlong t (Category.comp_id t)).lineBundle ⊗ (Dγ.pullbackAlong t
        (Category.comp_id t)).idealModule)))).H0 = 1 := by
  let ψ : SchemeHomOver t (𝟙 _) := ⟨t, Category.comp_id t⟩
  obtain ⟨i⟩ := RelEffCartierDiv.pullback_lineBundle_supported c U ψ E hEU
  obtain ⟨j⟩ := supportedTensorRestriction U Dγ hDγ t i
  have pos := (E.pullbackAlong t (Category.comp_id t)).isInvertible_I_of_supportedIn U
    (hEU.pullbackAlong _ _)
  have neg := (Dγ.pullbackAlong t (Category.comp_id t)).isInvertible_I_of_supportedIn U
    (hDγ.pullbackAlong _ _)
  exact rankOneOfEulerTest (pos.isInvertible_invModule.tensor neg.isInvertible_module)
    j hχ L hL s 𝒲 h1

end AlgebraicGeometry.RelPicard
