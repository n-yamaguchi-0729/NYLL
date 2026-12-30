/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Covering.Homotopy
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Topology.Homotopy.Equiv

/-!
# Homotopy equivalences and integral homology over coverings

Pulling back successively along a map, its homotopy inverse, and the
map again gives two neighboring composites inducing isomorphisms.
Cancelling these composites proves the result for the original map.
-/

@[expose] public section

open CategoryTheory Limits ContinuousMap

universe u

namespace EtaleHomotopy.CartesianCover.IntegralEquivalence

open Excision

private theorem isIso_last {C : Type*} [Category* C] {A B D E : C}
    (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ E) [IsIso (a ≫ b)] [IsIso (b ≫ c)] :
    IsIso c := by
  have := epi_of_epi a b
  refine ⟨inv (b ≫ c) ≫ b, (cancel_epi b).mp ?_, ?_⟩
  · rw [← Category.assoc, IsIso.hom_inv_id_assoc, Category.comp_id]
  · rw [Category.assoc, IsIso.inv_hom_id]

/-- If the two neighboring composites are equivalences, so is the original map. -/
theorem of_composites {X Y : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ X}
    (h : IntegralEquivalence (f ≫ g)) (k : IntegralEquivalence (g ≫ f)) :
    IntegralEquivalence f := by
  intro A P p hp i q s
  have t := IsPullback.of_hasPullback q g
  have r := IsPullback.of_hasPullback (pullback.snd q g) f
  have h₁ := h (hp.pullback_cover s) (r.paste_horiz t)
  have h₂ := k hp (t.paste_horiz s)
  refine ⟨fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ n).mpr ?_⟩
  let F := SSet.homologyFunctor Subdivision.integral.{u} n
  have e : IsIso (F.map (pullback.fst (pullback.snd q g) f) ≫ F.map (pullback.fst q g)) := by
    rw [← F.map_comp]
    exact (quasiIsoAt_iff_isIso_homologyMap _ n).mp (h₁.quasiIsoAt n)
  have e' : IsIso (F.map (pullback.fst q g) ≫ F.map i) := by
    rw [← F.map_comp]
    exact (quasiIsoAt_iff_isIso_homologyMap _ n).mp (h₂.quasiIsoAt n)
  exact isIso_last (F.map (pullback.fst (pullback.snd q g) f))
    (F.map (pullback.fst q g)) (F.map i)

/-- A simplicial homotopy equivalence is an integral equivalence over coverings. -/
theorem of_inverse {X Y : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ X}
    (h : SSet.Homotopy (f ≫ g) (𝟙 X)) (k : SSet.Homotopy (g ≫ f) (𝟙 Y)) :
    IntegralEquivalence f :=
  of_composites (of_homotopy_id h) (of_homotopy_id k)

/-- A homotopy equivalence of spaces induces an integral equivalence
of singular simplicial sets over coverings. -/
theorem singular_of_equiv {A B : TopCat.{u}} (f : A ⟶ B)
    (e : A ≃ₕ B) (h : e.toFun = f.hom) : IntegralEquivalence (TopCat.toSSet.map f) := by
  let g : B ⟶ A := TopCat.ofHom e.invFun
  have h₁ : Nonempty (TopCat.Homotopy (f ≫ g) (𝟙 A)) := by
    change (e.invFun.comp f.hom).Homotopic (ContinuousMap.id A)
    rw [← h]
    exact e.left_inv
  have h₂ : Nonempty (TopCat.Homotopy (g ≫ f) (𝟙 B)) := by
    change (f.hom.comp e.invFun).Homotopic (ContinuousMap.id B)
    rw [← h]
    exact e.right_inv
  have l := h₁.some.toSSet
  have r := h₂.some.toSSet
  rw [TopCat.toSSet.map_comp, TopCat.toSSet.map_id] at l r
  exact of_inverse l r

end EtaleHomotopy.CartesianCover.IntegralEquivalence
