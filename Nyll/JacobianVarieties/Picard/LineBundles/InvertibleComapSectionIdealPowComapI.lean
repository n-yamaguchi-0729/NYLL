/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.InvertibleSectionIdeal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealComapSupportSubsetRange
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealComapOpenImmersion
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivSum
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.SupportedInIEqMul
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.SupportedInOfPoint
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.InvertibleISupportedIn
public import Nyll.SchemeTheory.Sheaves.IdealSheafComap

/-! # Restricting a marked divisor to a component through its support -/

public section

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra AlgebraicCurve

namespace AlgebraicGeometry.RelPicard

namespace Component

theorem preimageSupport {X Y : Scheme.{u}} (i : Y ⟶ X) {W : X.Opens}
    {I : X.IdealSheafData} (h : (I.support : Set X) ⊆ (W : Set X)) :
    ((I.comap i).support : Set Y) ⊆ Set.range (i ⁻¹ᵁ W).ι := by
  rw [Scheme.IdealSheafData.support_comap, Scheme.Opens.range_ι]
  exact Set.preimage_mono h

theorem line {X Y : Scheme.{u}} (i : Y ⟶ X) (W : X.Opens)
    [IsOpenImmersion ((i ⁻¹ᵁ W).ι ≫ i)]
    {I : X.IdealSheafData} (inv : I.IsInvertible) (h : (I.support : Set X) ⊆ (W : Set X)) :
    (I.comap i).IsInvertible := by
  apply Scheme.IdealSheafData.IsInvertible.of_comap_of_support_subset_range (i ⁻¹ᵁ W).ι _
    (preimageSupport i h)
  rw [← Scheme.IdealSheafData.comap_comp]
  exact inv.comap_of_isOpenImmersion _

variable {R : Type u} [CommRing R] {C T : Scheme.{u}}
    {c : C ⟶ Spec (.of R)} [IsSeparated c] {t : T ⟶ Spec (.of R)}

theorem marked (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    (ε : SchemeHomOver (𝟙 _) c) (inside : Set.range ε.val ⊆ (U : Set C))
    (t : T ⟶ Spec (.of R)) (r : ℕ) :
    ∃ P : RelEffCartierDiv c r t, P.I = sectionIdeal c ε t ^ r ∧ P.SupportedIn U ∧
      (P.I.support : Set ↥(pullback c t)) ⊆ Set.range (rigSection c t ε) := by
  have over : (t ≫ ε.val) ≫ c = t := by rw [Category.assoc, ε.property, Category.comp_id]
  let A := RelEffCartierDiv.ofPoint c (t ≫ ε.val) over
  have ha : A.SupportedIn U :=
    RelEffCartierDiv.supportedIn_ofPoint _ over U fun x => inside ⟨t x, rfl⟩
  have graph : (A.I.support : Set ↥(pullback c t)) ⊆ Set.range (rigSection c t ε) := by
    let j := graphOver c (t ≫ ε.val) over
    change (j.ker.support : Set _) ⊆ Set.range j
    simp only [Scheme.Hom.support_ker, j.isClosedEmbedding.isClosed_range.closure_eq,
      Set.Subset.rfl]
  induction r with
  | zero =>
    refine ⟨RelEffCartierDiv.empty c t, ?_, ?_, ?_⟩
    · rw [RelEffCartierDiv.empty_I, pow_zero, Scheme.IdealSheafData.one_eq_top]
    · unfold RelEffCartierDiv.SupportedIn
      rw [RelEffCartierDiv.empty_I, Scheme.IdealSheafData.support_top]
      exact Set.empty_subset _
    · rw [RelEffCartierDiv.empty_I, Scheme.IdealSheafData.support_top]
      exact Set.empty_subset _
  | succ r ih =>
    obtain ⟨D, eq, hd, hs⟩ := ih
    obtain ⟨P, mul, hp⟩ := RelEffCartierDiv.exists_supportedIn_I_eq_mul_of_supportedIn U D A hd ha
    refine ⟨P, ?_, hp, ?_⟩
    · rw [mul, eq, pow_succ]
      rfl
    · rw [mul, Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup]
      exact Set.union_subset hs graph

variable {k : Type u} [Field k] (pt : Spec (.of k) ⟶ T)

omit [IsSeparated c] in
theorem fibreIdeal {e : ℕ} (D : RelEffCartierDiv c e t) :
    D.I.comap (pullback.fst (pullback.snd c t) pt) =
      (D.pullbackAlong pt rfl).I.comap (fibreIso c t pt (pt ≫ t) rfl).hom := by
  rw [← fibreIso_hom_baseChangeSnd c t pt (pt ≫ t) rfl, Scheme.IdealSheafData.comap_comp]
  rfl

theorem fibreLine (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    {e : ℕ} (D : RelEffCartierDiv c e t) (hd : D.SupportedIn U)
    {Y : Scheme.{u}} (i : Y ⟶ pullback (pullback.snd c t) pt)
    (W : (pullback (pullback.snd c t) pt).Opens) [IsOpenImmersion ((i ⁻¹ᵁ W).ι ≫ i)]
    (h : ∀ z, pullback.fst (pullback.snd c t) pt z ∈ D.I.support → z ∈ W) :
    (D.I.comap (i ≫ pullback.fst (pullback.snd c t) pt)).IsInvertible := by
  rw [Scheme.IdealSheafData.comap_comp]
  apply line i W
  · rw [fibreIdeal pt D]
    exact ((D.pullbackAlong pt rfl).isInvertible_I_of_supportedIn U
      (hd.pullbackAlong _ _)).comap_of_isOpenImmersion _
  · rw [Scheme.IdealSheafData.support_comap]
    intro z hz
    exact h z hz

end Component

theorem isInvertible_comap_sectionIdeal_pow_and_comap_I_of_isOpenImmersion
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsSeparated c]
    (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (hεU : Set.range ε.val ⊆ (U : Set C))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (r : ℕ) {e : ℕ} (D : RelEffCartierDiv c e t) (hDU : D.SupportedIn U)
    {k : Type u} [Field k] (pt : Spec (CommRingCat.of k) ⟶ T)
    {F₁ : Type u} [Field F₁] [Algebra k F₁] (M₁ : CurveModel k F₁)
    (i₁ : M₁.C ⟶ pullback (pullback.snd c t) pt)
    (W₁ : (pullback (pullback.snd c t) pt).Opens) [IsOpenImmersion ((i₁ ⁻¹ᵁ W₁).ι ≫ i₁)]
    (hD : ∀ y : ↥(pullback (pullback.snd c t) pt),
      (pullback.fst (pullback.snd c t) pt).base y ∈ D.I.support →
        y ∈ W₁)
    (hε : ∀ y : ↥(pullback (pullback.snd c t) pt),
      (pullback.fst (pullback.snd c t) pt).base y ∈ Set.range (rigSection c t ε).base →
        y ∈ W₁) :
    (((sectionIdeal c ε t) ^ r).comap (i₁ ≫ pullback.fst (pullback.snd c t) pt)).IsInvertible ∧
      (D.I.comap (i₁ ≫ pullback.fst (pullback.snd c t) pt)).IsInvertible := by
  obtain ⟨P, eq, hp, hs⟩ := Component.marked U ε hεU t r
  rw [← eq]
  exact ⟨Component.fibreLine pt U P hp i₁ W₁ (fun y hy => hε y (hs hy)),
    Component.fibreLine pt U D hDU i₁ W₁ hD⟩

end AlgebraicGeometry.RelPicard
