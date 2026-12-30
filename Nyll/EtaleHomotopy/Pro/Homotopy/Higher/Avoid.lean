/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Higher.Glue
public import Nyll.EtaleHomotopy.Pro.Homotopy.Higher.Dimension

/-!
# Moving a compact parameter space off the centers of attached cells

When the parameter space has smaller Hausdorff dimension than the
cells, perturb its chart to miss zero. The modified map lands in the
open neighborhood on which the radial deformation is defined. Both
homotopies fix the points already mapping into the old subspace.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MeasureTheory
open scoped unitInterval

universe u

namespace EtaleHomotopy.Higher

open Excision

variable {m : ℕ} {A B D P : TopCat.{u}} {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ P}
  {b : D ⟶ P} {U : Set B} {K : Type} [MetricSpace K] [CompactSpace K]

private theorem exists_shift (hd : dimH (Set.univ : Set K) < m)
    (a : C(K, Fin m → ℝ)) :
    ∃ v : C(K, SmallVector m), ∀ k, a k + (v k).val ≠ 0 := by
  obtain ⟨g, hg⟩ := exists_avoid_zero hd a (tolerance_pos m)
  let v : C(K, SmallVector m) :=
    ⟨fun k ↦ ⟨g k - a k, smallVector_of_dist (hg k).2⟩,
      (g.continuous.sub a.continuous).subtype_mk _⟩
  refine ⟨v, fun k ↦ ?_⟩
  change a k + (g k - a k) ≠ 0
  rw [add_sub_cancel]
  exact (hg k).1

/-- Homotope a map into the punctured neighborhood, keeping `S` fixed. -/
theorem Centers.avoidance (C : Centers m t U) (sq : IsPushout t l r b)
    (hd : dimH (Set.univ : Set K) < m) (f : C(K, P)) (S : Set K)
    (hf : ∀ k ∈ S, f k ∈ Set.range b) :
    ∃ g : C(K, P), f.HomotopicRel g S ∧ ∀ k, g k ∈ Space.neighborhood r b U := by
  obtain ⟨v, hv⟩ := exists_shift hd ((C.readOn sq).comp f)
  let H := (C.family sq v).hom.uncurry
  let g : C(K, P) := ⟨fun k ↦ H (f k, k, 1), by fun_prop⟩
  refine ⟨g, ⟨{
    toFun := fun z ↦ H (f z.2, z.2, z.1)
    continuous_toFun := by fun_prop
    map_zero_left := fun k ↦ C.family_zero sq v (f k) k
    map_one_left := fun _ ↦ rfl
    prop' := ?_ }⟩, fun k ↦ C.family_mem sq v (f k) k (hv k)⟩
  intro s k hk
  change C.family sq v (f k) (k, s) = f k
  obtain ⟨d, h⟩ := hf k hk
  rw [← h, Centers.family_right]

omit [CompactSpace K] in
private theorem retract_neighborhood (R : StrongDeformation (Space.old r b U))
    (g : C(K, P)) (hg : ∀ k, g k ∈ Space.neighborhood r b U)
    (S : Set K) (hs : ∀ k ∈ S, g k ∈ Set.range b) :
    ∃ p : C(K, D), g.HomotopicRel (b.hom.comp p) S := by
  let u : C(K, Space.neighborhood r b U) :=
    ⟨fun k ↦ ⟨g k, hg k⟩, g.continuous.subtype_mk _⟩
  refine ⟨R.p.hom.comp u, ⟨{
    toFun := fun z ↦ (R.paths (u z.2) (σ z.1)).val
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩⟩
  · exact (R.paths.hom.uncurry.continuous.comp
      ((u.continuous.comp continuous_snd).prodMk
        (unitInterval.continuous_symm.comp continuous_fst))).subtypeVal
  · intro k
    rw [unitInterval.symm_zero, R.one]
    rfl
  · intro k
    rw [unitInterval.symm_one, R.zero]
    rfl
  · intro s k hk
    obtain ⟨d, h⟩ := hs k hk
    have e : Space.old r b U d = u k := Subtype.ext h
    change (R.paths (u k) (σ s)).val = g k
    rw [← e, R.fixed]
    exact h

/-- After attaching cells above the dimension of `K`, every map from
`K` can be deformed into the old space relative to any prescribed subset
already mapping there. -/
theorem deform_attachment (sq : IsPushout t l r b) (H : NeighborhoodDeformation t)
    (C : Centers m t H.U) (hd : dimH (Set.univ : Set K) < m)
    (f : C(K, P)) (S : Set K) (hf : ∀ k ∈ S, f k ∈ Set.range b) :
    ∃ p : C(K, D), f.HomotopicRel (b.hom.comp p) S := by
  obtain ⟨g, ⟨F⟩, hg⟩ := C.avoidance sq hd f S hf
  have hs (k : K) (hk : k ∈ S) : g k ∈ Set.range b := by
    rw [← F.apply_one k, ContinuousMap.HomotopyRel.eq_fst F 1 hk]
    exact hf k hk
  let R := H.deformation.pushout (Space.restriction sq H.closed H.contains H.isOpen)
  obtain ⟨p, hp⟩ := retract_neighborhood R g hg S hs
  exact ⟨p, ContinuousMap.HomotopicRel.trans ⟨F⟩ hp⟩

end EtaleHomotopy.Higher
