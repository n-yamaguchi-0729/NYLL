/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Schemes.Sections.FinsetNormAppLESubLtImpFalse

/-! # A finite coordinate test for membership in a ball

Work on the torus itself. Compact induction separates the centre from
the complement of the projected ball. Intersecting two tests requires
only the intersection of their charts and the smaller of their radii.
-/

@[expose] public section

open CategoryTheory NeronModelInfra GoodReductionJacobian Topology

namespace AlgebraicGeometry

section
variable {G : Scheme.{0}} {f : G ⟶ Spec (.of ℂ)}

private abbrev CPoint (f : G ⟶ Spec (.of ℂ)) :=
  SchemeHomOver (𝟙 (Spec (.of ℂ))) f

private structure CoordinateTest (x : CPoint f) where
  chart : G.Opens
  center : ⊤ ≤ x.val ⁻¹ᵁ chart
  sections : Finset (Γ(G, chart))
  radius : ℝ
  pos : 0 < radius

private noncomputable def readSection (x : CPoint f) {U : G.Opens} (h : ⊤ ≤ x.val ⁻¹ᵁ U)
    (s : Γ(G, U)) : ℂ := (Scheme.ΓSpecIso (.of ℂ)).hom ((x.val.appLE U ⊤ h) s)

private def accepts {x : CPoint f} (T : CoordinateTest x) (y : CPoint f) : Prop :=
  ∃ h : ⊤ ≤ y.val ⁻¹ᵁ T.chart, ∀ s ∈ T.sections,
    ‖readSection y h s - readSection x T.center s‖ < T.radius

private theorem combineTests {x : CPoint f} (L R : CoordinateTest x) :
    ∃ T : CoordinateTest x, ∀ y, accepts T y → accepts L y ∧ accepts R y := by
  classical
  let W := L.chart ⊓ R.chart
  let res (T : CoordinateTest x) (i : W ≤ T.chart) :=
    G.presheaf.map (homOfLE i).op
  let fs := L.sections.image (res L inf_le_left) ∪ R.sections.image (res R inf_le_right)
  have hx : ⊤ ≤ x.val ⁻¹ᵁ W := by
    dsimp only [W]
    rw [Scheme.Hom.preimage_inf]
    exact le_inf L.center R.center
  let T : CoordinateTest x := ⟨W, hx, fs, min L.radius R.radius, lt_min L.pos R.pos⟩
  refine ⟨T, fun y hy => ?_⟩
  obtain ⟨mem, close⟩ := hy
  have one (A : CoordinateTest x) (i : W ≤ A.chart) (le : T.radius ≤ A.radius)
      (sub : A.sections.image (res A i) ⊆ fs) : accepts A y := by
    have h := mem.trans (y.val.preimage_mono i)
    refine ⟨h, fun s hs => ?_⟩
    have eq (p : CPoint f) (j : ⊤ ≤ p.val ⁻¹ᵁ W) (k : ⊤ ≤ p.val ⁻¹ᵁ A.chart) :
        readSection p j (res A i s) = readSection p k s := by
      dsimp only [readSection, res]
      congr 1
      rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
    rw [← eq y mem h, ← eq x hx A.center]
    exact lt_of_lt_of_le (close _ (sub (Finset.mem_image_of_mem _ hs))) le
  exact ⟨one L inf_le_left (min_le_left _ _) Finset.subset_union_left,
    one R inf_le_right (min_le_right _ _) Finset.subset_union_right⟩

end

theorem exists_finset_forall_pointEquiv_eq_coe_mem_ball_of_differentiableOn_appLE_of_isSeparated
    {G : Scheme.{0}} {f : G ⟶ Spec (CommRingCat.of ℂ)} [IsSeparated f] {g : ℕ}
    (Λ : Submodule ℤ (Fin g → ℂ))
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup))
    (hL1 : ∃ b₀ : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ), Λ = Submodule.span ℤ (Set.range b₀))
    (hAN : ∀ (U : G.Opens) (φ : Γ(G, U)),
      IsOpen {v : Fin g → ℂ | ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).val ⁻¹ᵁ U} ∧
      ∃ F : (Fin g → ℂ) → ℂ,
        DifferentiableOn ℂ F {v : Fin g → ℂ | ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).val
          ⁻¹ᵁ U} ∧
        ∀ (v : Fin g → ℂ) (h : ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).val ⁻¹ᵁ U),
          F v = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((((e.symm (v : (Fin g → ℂ) ⧸
            Λ.toAddSubgroup)).val.appLE U ⊤ h) φ))) :
    ∀ (v₀ : Fin g → ℂ) (r : ℝ), 0 < r →
      ∃ (U : G.Opens) (fs : Finset (Γ(G, U))) (ε : ℝ) (h₀ : ⊤ ≤ (e.symm (v₀ : (Fin g → ℂ) ⧸
        Λ.toAddSubgroup)).val ⁻¹ᵁ U), 0 < ε ∧
        ∀ (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) (hP : ⊤ ≤ P.val ⁻¹ᵁ U),
          (∀ φ ∈ fs, ‖(Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((P.val.appLE U ⊤ hP) φ) -
              (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((e.symm (v₀ : (Fin g → ℂ) ⧸
                Λ.toAddSubgroup)).val.appLE U ⊤ h₀) φ)‖ < ε) →
          ∃ w ∈ Metric.ball v₀ r, e P = (w : (Fin g → ℂ) ⧸ Λ.toAddSubgroup) := by
  classical
  intro v₀ r hr
  let Q := (Fin g → ℂ) ⧸ Λ.toAddSubgroup
  let q : (Fin g → ℂ) → Q := QuotientAddGroup.mk
  let x := e.symm (q v₀)
  let W := q '' Metric.ball v₀ r
  have compact : IsCompact (Wᶜ) := by
    obtain ⟨b, hb⟩ := hL1
    have : DiscreteTopology Λ := by rw [hb]; infer_instance
    have : IsZLattice ℝ Λ := by subst Λ; infer_instance
    have cov : Set.range q = Set.univ :=
      Set.range_eq_univ.mpr (QuotientAddGroup.isQuotientMap_mk Λ.toAddSubgroup).surjective
    have all := IsZLattice.isCompact_range_of_periodic Λ q continuous_quot_mk
      (fun z w hw => QuotientAddGroup.eq_iff_sub_mem.mpr (by
        rw [add_sub_cancel_left]
        exact hw))
    rw [cov] at all
    exact all.of_isClosed_subset
      (IsOpen.isClosed_compl (QuotientAddGroup.isOpenMap_coe _ Metric.isOpen_ball))
      (Set.subset_univ _)
  have op {y : CPoint f} (T : CoordinateTest y) :
      IsOpen {a : Q | accepts T (e.symm a)} := by
    rw [← (QuotientAddGroup.isQuotientMap_mk Λ.toAddSubgroup).isOpen_preimage]
    let D := {v : Fin g → ℂ | ⊤ ≤ (e.symm (q v)).val ⁻¹ᵁ T.chart}
    let O := fun s : Γ(G, T.chart) => {v : Fin g → ℂ |
      ∃ h : ⊤ ≤ (e.symm (q v)).val ⁻¹ᵁ T.chart,
        ‖readSection (e.symm (q v)) h s - readSection y T.center s‖ < T.radius}
    have openO (s : Γ(G, T.chart)) : IsOpen (O s) := by
      obtain ⟨od, F, diff, val⟩ := hAN T.chart s
      have eq : O s = D ∩ F ⁻¹' Metric.ball (readSection y T.center s) T.radius := by
        ext v
        change _ ↔ _ ∧ dist (F v) _ < T.radius
        rw [dist_eq_norm]
        constructor
        · rintro ⟨h, close⟩
          exact ⟨h, by rw [val v h]; exact close⟩
        · rintro ⟨h, close⟩
          rw [val v h] at close
          exact ⟨h, close⟩
      rw [eq]
      exact diff.continuousOn.isOpen_inter_preimage od Metric.isOpen_ball
    have eq : q ⁻¹' {a : Q | accepts T (e.symm a)} =
        D ∩ ⋂ s ∈ T.sections, O s := by
      ext v
      constructor
      · rintro ⟨h, close⟩
        exact ⟨h, Set.mem_iInter₂.mpr fun s hs => ⟨h, close s hs⟩⟩
      · rintro ⟨h, close⟩
        refine ⟨h, fun s hs => ?_⟩
        obtain ⟨_, bound⟩ := Set.mem_iInter₂.mp close s hs
        exact bound
    rw [eq]
    exact (hAN T.chart 0).1.inter (isOpen_biInter_finset fun s _ => openO s)
  let avoids := fun S : Set Q => ∃ T : CoordinateTest x, ∀ a ∈ S, ¬ accepts T (e.symm a)
  have separate : avoids (Wᶜ) := by
    refine compact.induction_on (p := avoids) ?_ ?_ ?_ ?_
    · exact ⟨⟨⊤, by rw [Scheme.Hom.preimage_top], ∅, 1, zero_lt_one⟩,
        fun _ h => h.elim⟩
    · rintro _ _ sub ⟨T, h⟩
      exact ⟨T, fun a ha => h a (sub ha)⟩
    · rintro _ _ ⟨L, hl⟩ ⟨R, hr'⟩
      obtain ⟨T, h⟩ := combineTests L R
      exact ⟨T, fun a ha close => ha.elim
        (fun m => hl a m (h _ close).1) (fun m => hr' a m (h _ close).2)⟩
    · intro a ha
      have ne : x ≠ e.symm a := fun h =>
        ha ⟨v₀, Metric.mem_ball_self hr, e.symm.injective h⟩
      obtain ⟨U, V, hx, hy, A, B, δ, pos, dis⟩ :=
        exists_finset_forall_norm_appLE_sub_lt_imp_false_of_ne_of_isSeparated x (e.symm a) ne
      let T : CoordinateTest (e.symm a) := ⟨V, hy, B, δ, pos⟩
      have mem : accepts T (e.symm a) :=
        ⟨hy, fun _ _ => by rw [sub_self, norm_zero]; exact pos⟩
      refine ⟨_, mem_nhdsWithin_of_mem_nhds ((op T).mem_nhds mem), ⟨U, hx, A, δ, pos⟩, ?_⟩
      rintro b ⟨j, hj⟩ ⟨i, hi⟩
      exact dis (e.symm b) i j hi hj
  obtain ⟨T, out⟩ := separate
  refine ⟨T.chart, T.sections, T.radius, T.center, T.pos, fun P h close => ?_⟩
  have hit : e P ∈ W := by
    by_contra far
    apply out (e P) far
    rw [Equiv.symm_apply_apply]
    exact ⟨h, close⟩
  obtain ⟨w, hw, eq⟩ := hit
  exact ⟨w, hw, eq.symm⟩

end AlgebraicGeometry
