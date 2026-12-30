/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.LineBundles.FiniteFinrankSubschemeComapSectionIdealPowComapI

/-! # Vanishing of the section divisor away from its support -/

public section

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace AlgebraicGeometry.RelPicard

theorem Component.sectionFamily {R : Type u} [CommRing R] {C T : Scheme.{u}}
    (c : C ⟶ Spec (.of R)) [IsSeparated c] (σ : SchemeHomOver (𝟙 _) c)
    (t : T ⟶ Spec (.of R)) :
    ∃ D : RelEffCartierDiv c 1 t, D.I = sectionIdeal c σ t ∧
      (D.I.support : Set _) = Set.range (rigSection c t σ) := by
  have comm : (t ≫ σ.val) ≫ c = t := by rw [Category.assoc, σ.property, Category.comp_id]
  let j := graphOver c (t ≫ σ.val) comm
  refine ⟨RelEffCartierDiv.ofPoint c (t ≫ σ.val) comm, rfl, ?_⟩
  change (j.ker.support : Set _) = Set.range j
  rw [Scheme.Hom.support_ker, j.isClosedEmbedding.isClosed_range.closure_eq]

theorem Component.missed {X Y : Scheme.{u}} (i : Y ⟶ X) (I : X.IdealSheafData)
    (h : Disjoint (Set.range i) (I.support : Set X)) : I.comap i = ⊤ := by
  apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
  rw [Scheme.IdealSheafData.support_comap]
  exact le_bot_iff.mp fun x hx => (Set.disjoint_left.mp h ⟨x, rfl⟩ hx).elim

theorem comap_sectionIdeal_eq_top_and_finrank_eq_zero_of_forall_notMem_support
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsSeparated c]
    (σ : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    {k : Type u} [Field k] (t : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (J : (pullback c t).IdealSheafData)
    (hJ : ∀ x ∈ Set.range (rigSection c t σ), x ∉ J.support) :
    (sectionIdeal c σ t).comap J.subschemeι = ⊤ ∧
      ((sectionIdeal c σ t).comap J.subschemeι).IsInvertible ∧
      IsFinite (((sectionIdeal c σ t).comap J.subschemeι).subschemeι ≫
        J.subschemeι ≫ pullback.snd c t) ∧
      ∀ q : Spec (CommRingCat.of k),
        (((sectionIdeal c σ t).comap J.subschemeι).subschemeι ≫
          J.subschemeι ≫ pullback.snd c t).finrank q =
          0 := by
  obtain ⟨D, eq, range⟩ := Component.sectionFamily c σ t
  rw [← eq, Component.missed J.subschemeι D.I (by
    rw [J.range_subschemeι, range]
    exact Set.disjoint_left.mpr fun x hx hxσ => hJ x hxσ hx)]
  exact ⟨rfl, Scheme.IdealSheafData.isInvertible_top, inferInstance,
    Scheme.Hom.finrank_eq_zero_of_isEmpty _⟩

end AlgebraicGeometry.RelPicard
