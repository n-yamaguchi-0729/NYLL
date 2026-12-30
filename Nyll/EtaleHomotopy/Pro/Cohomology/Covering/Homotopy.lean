/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Covering.Equivalence
public import Nyll.EtaleHomotopy.Pro.Cohomology.Covering.Null
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance

/-!
# Pullback along a map homotopic to the identity

Transport along the homotopy gives an isomorphism between the two
coverings. The map from the pullback to the original covering is
homotopic to this isomorphism via the lifted homotopy.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.CartesianCover

open Excision

variable {A B C P : SSet.{u}} {p : A ⟶ B}

private theorem whisker_vertical {f g : B ⟶ B} (H : SSet.Homotopy f g)
    (q : C ⟶ B) (x : C _⦋0⦌) :
    (whisker q H (𝟙 B)).toSimplicialObjectHomotopy.h 0 x =
      H.toSimplicialObjectHomotopy.h 0 (q.app _ x) := by
  let z := (SSet.prodStdSimplex₁.nonDegenerateEquiv (p := 0) 0).val
  have e : SSet.yonedaEquiv.symm (q.app _ x) = SSet.yonedaEquiv.symm x ≫ q := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change _ = (SSet.yonedaEquiv.symm (q.app _ x) ▷ Δ[1] ≫ H.h).app _ z
  rw [e, comp_whiskerRight, Category.assoc]
  rfl

variable {f : B ⟶ B} {i : P ⟶ A} {q : P ⟶ B}

private theorem transport_isIso (hp : CartesianCover p) (s : IsPullback i q p f)
    (H : SSet.Homotopy f (𝟙 B)) {j : P ⟶ A} (hj : j ≫ p = q)
    (h : ∀ x : P _⦋0⦌, Tracks p (H.toSimplicialObjectHomotopy.h 0 (q.app _ x))
      (i.app _ x) (j.app _ x)) : IsIso j := by
  let K := whisker p H (𝟙 B)
  obtain ⟨a, ha, h'⟩ := hp.transport_reverse K.toSimplicialObjectHomotopy
    (v := 𝟙 _) (by rw [Category.id_comp, Category.id_comp, Category.comp_id])
  rw [Category.comp_id] at ha
  let t := s.lift a p ha
  have et : t ≫ i = a := s.lift_fst _ _ _
  have ht : t ≫ q = p := s.lift_snd _ _ _
  have w (x : A _⦋0⦌) : Tracks p (H.toSimplicialObjectHomotopy.h 0 (p.app _ x))
      (a.app _ x) x := by
    rw [← whisker_vertical]
    exact h' x
  refine ⟨t, s.hom_ext ?_ ?_, hp.map_ext ?_ ?_⟩
  · rw [Category.assoc, et, Category.id_comp]
    apply hp.map_ext (by rw [Category.assoc, ha, ← Category.assoc, hj, s.w])
    intro x
    have e := w (j.app _ x)
    rw [show p.app _ (j.app _ x) = q.app _ x from
      ConcreteCategory.congr_hom (NatTrans.congr_app hj _) x] at e
    exact hp.unique_src e (h x)
  · rw [Category.assoc, ht, hj, Category.id_comp]
  · rw [Category.assoc, hj, ht, Category.id_comp]
  · intro x
    have e := h (t.app _ x)
    rw [show q.app _ (t.app _ x) = p.app _ x from
      ConcreteCategory.congr_hom (NatTrans.congr_app ht _) x,
      show i.app _ (t.app _ x) = a.app _ x from
      ConcreteCategory.congr_hom (NatTrans.congr_app et _) x] at e
    exact hp.unique_tgt e (w x)

/-- A pullback of a covering along a map homotopic to the identity is
homotopic to an isomorphism. -/
theorem homotopic_iso (hp : CartesianCover p) (s : IsPullback i q p f)
    (H : SSet.Homotopy f (𝟙 B)) :
    ∃ j : P ⟶ A, IsIso j ∧ Nonempty (SSet.Homotopy i j) := by
  let K := whisker q H (𝟙 B)
  obtain ⟨L, hL, eL⟩ := hp.lift_homotopy K (u := i) (by rw [Category.comp_id, s.w])
  let j := SSet.ι₁ ≫ L
  have hj : j ≫ p = q := by
    rw [show j = SSet.ι₁ ≫ L from rfl, Category.assoc, hL, K.h₁, Category.id_comp,
      Category.comp_id]
  refine ⟨j, transport_isIso hp s H hj ?_, ?_⟩
  · intro x
    rw [← whisker_vertical, ← eL]
    exact along_of_lift K L hL x
  · rw [← eL]
    exact ⟨homotopy L⟩

/-- Integral homology over all coverings is invariant under a homotopy to the identity. -/
theorem IntegralEquivalence.of_homotopy_id (H : SSet.Homotopy f (𝟙 B)) :
    IntegralEquivalence f := by
  intro A P p hp i q s
  obtain ⟨j, hj, ⟨K⟩⟩ := hp.homotopic_iso s H
  refine ⟨fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ n).mpr ?_⟩
  change IsIso (SSet.homologyMap i Subdivision.integral.{u} n)
  rw [K.congr_homologyMap]
  exact inferInstanceAs (IsIso ((SSet.homologyFunctor Subdivision.integral.{u} n).map j))

end EtaleHomotopy.CartesianCover
