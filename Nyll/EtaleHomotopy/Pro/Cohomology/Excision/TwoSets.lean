/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Excision.Simplicial
public import Mathlib.Topology.Category.TopCat.EpiMono

/-!
# Small simplices for two subsets

The union of the singular simplicial sets of two subspaces admits
maps from either subspace and is functorial under maps of pairs.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Excision

open Subdivision

variable {X Y : TopCat.{u}} (U V : Set X) {n : ℕ}

/-- The singular simplices lying in either of two subsets. -/
def twoSets : (TopCat.toSSet.obj X).Subcomplex :=
  smallSimplices (fun i : Bool ↦ cond i U V)

/-- Membership in the two-set subcomplex is an alternative on the
image of the simplex. -/
theorem mem_twoSets (x : TopCat.toSSet.obj X _⦋n⦌) :
    x ∈ (twoSets U V).obj _ ↔
      (∀ t, TopCat.toSSetObjEquiv X _ x t ∈ U) ∨
      (∀ t, TopCat.toSSetObjEquiv X _ x t ∈ V) := by
  rw [twoSets, mem_smallSimplices]
  constructor
  · rintro ⟨i, h⟩
    cases i with
    | false => exact Or.inr h
    | true => exact Or.inl h
  · rintro (h | h)
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩

/-- Inclusion of a subspace is a monomorphism. -/
theorem mono_inclusion : Mono (inclusion U) :=
  (TopCat.mono_iff_injective _).mpr Subtype.val_injective

/-- The first subspace maps to the two-set subcomplex. -/
def first : TopCat.toSSet.obj (TopCat.of U) ⟶ (twoSets U V).toSSet :=
  SSet.Subcomplex.lift (TopCat.toSSet.map (inclusion U)) (by
    rintro ⟨⟨n⟩⟩ _ ⟨x, rfl⟩
    exact (mem_twoSets U V _).mpr (Or.inl fun t ↦ (TopCat.toSSetObjEquiv _ _ x t).property))

/-- Composition with the ambient inclusion recovers the first inclusion. -/
theorem first_ι :
    first U V ≫ (twoSets U V).ι = TopCat.toSSet.map (inclusion U) := rfl

/-- The first inclusion is a monomorphism. -/
theorem mono_first : Mono (first U V) := by
  have := mono_inclusion U
  exact mono_of_mono_fac (first_ι U V)

/-- Restrict a singular simplex to a subspace containing its image. -/
def intoSubset (x : TopCat.toSSet.obj X _⦋n⦌)
    (h : ∀ t, TopCat.toSSetObjEquiv X _ x t ∈ U) :
    TopCat.toSSet.obj (TopCat.of U) _⦋n⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of U) _).symm
    ⟨fun t ↦ ⟨TopCat.toSSetObjEquiv X _ x t, h t⟩,
      (TopCat.toSSetObjEquiv X _ x).continuous.subtype_mk h⟩

/-- A two-set simplex whose image lies in the first subset belongs to
the image of the first inclusion. -/
theorem mem_range_first (x : (twoSets U V).toSSet _⦋n⦌)
    (h : ∀ t, TopCat.toSSetObjEquiv X _ x.val t ∈ U) :
    x ∈ Set.range ((first U V).app _) :=
  ⟨intoSubset U x.val h, rfl⟩

/-- The second subset contains each simplex outside the first summand. -/
theorem mem_second (x : (twoSets U V).toSSet _⦋n⦌)
    (h : x ∉ Set.range ((first U V).app _)) :
    ∀ t, TopCat.toSSetObjEquiv X _ x.val t ∈ V :=
  ((mem_twoSets U V _).mp x.property).resolve_left (fun h' ↦ h (mem_range_first U V x h'))

/-- Two open subsets covering the space give an integral homology equivalence. -/
theorem quasiIso_twoSets (hU : IsOpen U) (hV : IsOpen V) (h : ∀ x, x ∈ U ∨ x ∈ V) :
    QuasiIso (integralChains.map (twoSets U V).ι) := by
  refine quasiIso_smallSimplices (fun i : Bool ↦ cond i U V) ?_ ?_
  · rintro (_ | _)
    · exact hV
    · exact hU
  · intro x
    obtain hx | hx := h x
    · exact ⟨true, hx⟩
    · exact ⟨false, hx⟩

variable {U V} {U' V' : Set Y} (f : X ⟶ Y)
  (hU : Set.MapsTo f U U') (hV : Set.MapsTo f V V')

/-- Restriction of a map to subspaces. -/
def subspaceMap : TopCat.of U ⟶ TopCat.of U' :=
  TopCat.ofHom ⟨fun x ↦ ⟨f x, hU x.property⟩,
    (f.hom.continuous.comp continuous_subtypeVal).subtype_mk _⟩

/-- A map respecting the two subsets induces a map of small simplices. -/
def twoSetsMap : (twoSets U V).toSSet ⟶ (twoSets U' V').toSSet :=
  SSet.Subcomplex.lift ((twoSets U V).ι ≫ TopCat.toSSet.map f) (by
    rintro ⟨⟨n⟩⟩ _ ⟨x, rfl⟩
    obtain hx | hx := (mem_twoSets U V _).mp x.property
    · exact (mem_twoSets U' V' _).mpr (Or.inl fun t ↦ hU (hx t))
    · exact (mem_twoSets U' V' _).mpr (Or.inr fun t ↦ hV (hx t)))

/-- The map of pairs is compatible with the inclusion of the first subset. -/
theorem first_twoSetsMap :
    first U V ≫ twoSetsMap f hU hV =
      TopCat.toSSet.map (subspaceMap f hU) ≫ first U' V' := rfl

/-- The map of pairs is compatible with the ambient inclusion. -/
theorem twoSetsMap_ι :
    twoSetsMap f hU hV ≫ (twoSets U' V').ι = (twoSets U V).ι ≫ TopCat.toSSet.map f := rfl

end EtaleHomotopy.Excision
