/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.SmallOpens

/-!
# Simultaneous choices in bounded horizontal degrees

For a fixed vertical degree, first collect images of the prescribed
compact subsets under all horizontal operators. Enlarge the resulting
compact sets to quasi-compact opens in the permitted loci. Intersect
their inverse images under all operators to enforce compatibility.
Only the horizontal direction is truncated.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.BoundedRefinement

variable {X : SimplicialObject Scheme.{u}} {N : ℕ}

/-- A horizontal degree at most `N`. -/
abbrev Degree (N : ℕ) := Fin (N + 1)

/-- The corresponding object in the indexing category. -/
abbrev idx (s : Degree N) := op ⦋s.val⦌
local instance (s t : Degree N) : Finite (idx s ⟶ idx t) :=
  Finite.of_injective (fun a : idx s ⟶ idx t => (a.unop : ⦋t.val⦌ ⟶ ⦋s.val⦌))
    (fun _ _ h => Quiver.Hom.unop_inj h)

variable (U : SimplicialHypercover X) (n : ℕ)

/-- The scheme in a chosen bidegree. -/
abbrev space (s : Degree N) : Scheme.{u} := (U.row (idx s)).obj n trivial

/-- A family of subsets in a fixed vertical degree. -/
abbrev Sets (N : ℕ) := ∀ s : Degree N, Set (space U n s)

/-- Closure under horizontal simplicial operators in degrees at most `N`. -/
def Stable (A : Sets U n N) : Prop :=
  ∀ {s t : Degree N} (a : idx s ⟶ idx t),
    Set.MapsTo ((U.map a).app n trivial) (A s) (A t)

variable {U n}

/-- The union of all horizontal images of a family. -/
def saturation (A : Sets U n N) (t : Degree N) : Set (space U n t) :=
  ⋃ (s : Degree N) (a : idx s ⟶ idx t), (U.map a).app n trivial '' A s

theorem compact_saturation (A : Sets U n N) (hc : ∀ s, IsCompact (A s)) (t : Degree N) :
    IsCompact (saturation A t) :=
  isCompact_iUnion fun s => isCompact_iUnion fun a =>
    (hc s).image ((U.map a).app n trivial).continuous

theorem Stable.saturation_subset {A W : Sets U n N} (hw : Stable U n W)
    (h : ∀ s, A s ⊆ W s) (t : Degree N) : saturation A t ⊆ W t :=
  Set.iUnion_subset fun s => Set.iUnion_subset fun a =>
    Set.image_subset_iff.mpr fun _ hx => hw a (h s hx)

/-- The largest subfamily carried into the given family by all horizontal maps. -/
def interiorFamily (A : Sets U n N) (s : Degree N) : Set (space U n s) :=
  ⋂ (t : Degree N) (a : idx s ⟶ idx t), (U.map a).app n trivial ⁻¹' A t

theorem open_interiorFamily (A : Sets U n N) (ho : ∀ s, IsOpen (A s)) (s : Degree N) :
    IsOpen (interiorFamily A s) :=
  isOpen_iInter_of_finite fun t => isOpen_iInter_of_finite fun a =>
    (ho t).preimage ((U.map a).app n trivial).continuous

theorem mem_interiorFamily {A : Sets U n N} {s : Degree N} {x : space U n s} :
    x ∈ interiorFamily A s ↔
      ∀ (t : Degree N) (a : idx s ⟶ idx t), (U.map a).app n trivial x ∈ A t := by
  simp only [interiorFamily, Set.mem_iInter, Set.mem_preimage]

theorem interiorFamily_subset (A : Sets U n N) (s : Degree N) : interiorFamily A s ⊆ A s := by
  intro x hx
  have h := mem_interiorFamily.mp hx s (𝟙 _)
  rw [U.map_id] at h
  exact h

theorem stable_interiorFamily (A : Sets U n N) : Stable U n (interiorFamily A) := by
  intro s t a x hx
  apply mem_interiorFamily.mpr
  intro r b
  have h := mem_interiorFamily.mp hx r (a ≫ b)
  rw [U.map_comp] at h
  exact h

theorem subset_interiorFamily {A B : Sets U n N} (h : ∀ s, saturation A s ⊆ B s)
    (s : Degree N) : A s ⊆ interiorFamily B s := by
  intro x hx
  apply mem_interiorFamily.mpr
  intro t a
  exact h t (Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨a, x, hx, rfl⟩⟩)

/-- Stable quasi-compact opens containing prescribed compact sets. -/
theorem exists_stable_opens [LocallyNoetherianLevels X] (A W : Sets U n N)
    (hc : ∀ s, IsCompact (A s)) (ho : ∀ s, IsOpen (W s)) (hw : Stable U n W)
    (h : ∀ s, A s ⊆ W s) :
    ∃ B : Sets U n N, Stable U n B ∧
      ∀ s, IsCompact (B s) ∧ IsOpen (B s) ∧ A s ⊆ B s ∧ B s ⊆ W s := by
  choose Z hZ hO hA hW using fun s =>
    PrespectralSpace.exists_isCompact_and_isOpen_between (compact_saturation A hc s)
      (ho s) (hw.saturation_subset h s)
  refine ⟨interiorFamily Z, stable_interiorFamily Z, fun s => ⟨?_, open_interiorFamily Z hO s,
    subset_interiorFamily hA s, (interiorFamily_subset Z s).trans (hW s)⟩⟩
  have := LocallyNoetherianLevels.level (X := X) (idx s)
  have := LocallyOfFiniteType.isLocallyNoetherian ((U.row (idx s)).π n trivial)
  exact compact_of_subset_open (hO s) (hZ s) (interiorFamily_subset Z s)

end EtaleHomotopy.BoundedRefinement
