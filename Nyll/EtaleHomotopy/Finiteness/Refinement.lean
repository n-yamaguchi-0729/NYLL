/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.Induction
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective

/-!
# Noetherian refinement in any bounded horizontal range

The resulting rows are genuine hypercovers in every vertical degree.
The horizontal operators and all simplicial identities hold on the full
subcategory in degrees zero through the chosen bound.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy.BoundedRefinement

variable {X : SimplicialObject Scheme.{u}} {U : SimplicialHypercover X} {N : ℕ}

/-- A noetherian open refinement over the full subcategory of horizontal
degrees at most `N`. -/
structure Refinement (U : SimplicialHypercover X) (N : ℕ) where
  /-- A full vertical hypercover in each permitted horizontal degree. -/
  row (s : Degree N) : Hypercover (X.obj (idx s))
  /-- Each bidegree is noetherian. -/
  noetherian (s : Degree N) (n : ℕ) : AlgebraicGeometry.IsNoetherian ((row s).obj n trivial)
  /-- The maps of hypercovers in the horizontal direction. -/
  map {s t : Degree N} (a : idx s ⟶ idx t) : (row s).Hom (row t) (X.map a)
  /-- Horizontal identities. -/
  map_id (s : Degree N) (n : ℕ) : (map (𝟙 (idx s))).app n trivial = 𝟙 _
  /-- Horizontal composition. -/
  map_comp {s t r : Degree N} (a : idx s ⟶ idx t) (b : idx t ⟶ idx r) (n : ℕ) :
    (map (a ≫ b)).app n trivial = (map a).app n trivial ≫ (map b).app n trivial
  /-- Inclusion in the original rows. -/
  inclusion (s : Degree N) : (row s).Hom (U.row (idx s)) (𝟙 _)
  /-- The refinement is open in every bidegree. -/
  isOpenImmersion (s : Degree N) (n : ℕ) : IsOpenImmersion ((inclusion s).app n trivial)
  /-- Compatibility of the inclusions with the horizontal maps. -/
  naturality {s t : Degree N} (a : idx s ⟶ idx t) (n : ℕ) :
    (map a).app n trivial ≫ (inclusion t).app n trivial =
      (inclusion s).app n trivial ≫ (U.map a).app n trivial

attribute [instance] Refinement.isOpenImmersion

variable {V : Family U N} (h : ∀ n, Valid V n)

/-- The open subdiagram of a row obtained from a compatible family of opens. -/
def rowPart (s : Degree N) : (U.row (idx s)).toEtaleDiagram.OpenPart where
  part m _ := ⟨V m s, (h (m + 1)).opened m (Nat.lt_succ_self m) s⟩
  stable {m k} a _ _ :=
    (h (max m k + 1)).vertical (Nat.lt_succ_of_le (le_max_left m k))
      (Nat.lt_succ_of_le (le_max_right m k)) s a

theorem rowPart_surjective (s : Degree N) (n : ℕ) :
    Surjective ((rowPart h s).diagram.comparison n trivial) := by
  let A := rowPart h s
  let φ := A.inclusion.prior n trivial
  have : Mono φ.matchingMap :=
    φ.mono_matchingMap fun m _ => inferInstanceAs (Mono (A.part m trivial).ι)
  constructor
  intro y
  have hy : φ.matchingMap y ∈ boundaries V n s := by
    change φ.matchingMap y ∈ (((h n).prior s).region : Set _)
    rw [← ((h n).prior s).range_matchingMap]
    exact ⟨y, rfl⟩
  obtain ⟨x, hx, he⟩ := (h (n + 1)).covers n (Nat.lt_succ_self n) s hy
  have hm : x ∈ (A.part n trivial : Set _) := hx
  rw [← Scheme.Opens.range_ι] at hm
  obtain ⟨z, rfl⟩ := hm
  refine ⟨z, φ.matchingMap.injective ?_⟩
  change (A.diagram.comparison n trivial ≫ (A.inclusion.prior n trivial).matchingMap) z = _
  rw [← A.inclusion.comparison_naturality]
  exact he

/-- Vertical restriction produces a hypercover. -/
def rowCover (s : Degree N) : Hypercover (X.obj (idx s)) where
  toEtaleDiagram := (rowPart h s).diagram
  surjective := rowPart_surjective h s

/-- The original horizontal operators restrict to the new hypercovers. -/
def rowMap {s t : Degree N} (a : idx s ⟶ idx t) :
    (rowCover h s).Hom (rowCover h t) (X.map a) :=
  (rowPart h s).restrictHom (rowPart h t) (U.map a)
    fun m _ => (h (m + 1)).horizontal m (Nat.lt_succ_self m) a

/-- The open inclusion of a restricted row. -/
def rowInclusion (s : Degree N) : (rowCover h s).Hom (U.row (idx s)) (𝟙 _) :=
  (rowPart h s).inclusion

instance (s : Degree N) (n : ℕ) : IsOpenImmersion ((rowInclusion h s).app n trivial) :=
  inferInstanceAs (IsOpenImmersion ((rowPart h s).part n trivial).ι)

@[reassoc]
theorem rowMap_naturality {s t : Degree N} (a : idx s ⟶ idx t) (n : ℕ) :
    (rowMap h a).app n trivial ≫ (rowInclusion h t).app n trivial =
    (rowInclusion h s).app n trivial ≫ (U.map a).app n trivial :=
  Scheme.Hom.resLE_comp_ι _ ((h (n + 1)).horizontal n (Nat.lt_succ_self n) a)

theorem rowMap_id (s : Degree N) (n : ℕ) :
    (rowMap h (𝟙 (idx s))).app n trivial = 𝟙 _ := by
  rw [← cancel_mono ((rowInclusion h s).app n trivial), rowMap_naturality, U.map_id,
    Category.comp_id, Category.id_comp]

theorem rowMap_comp {s t r : Degree N} (a : idx s ⟶ idx t) (b : idx t ⟶ idx r) (n : ℕ) :
    (rowMap h (a ≫ b)).app n trivial =
      (rowMap h a).app n trivial ≫ (rowMap h b).app n trivial := by
  rw [← cancel_mono ((rowInclusion h r).app n trivial), rowMap_naturality, U.map_comp,
    Category.assoc, rowMap_naturality, rowMap_naturality_assoc]

/-- Assemble the new hypercovers and their open inclusions over the given range. -/
def refinement (hb : NoetherianLevels X) : Refinement U N where
  row := rowCover h
  noetherian s n := by
    have := hb (idx s)
    have := LocallyOfFiniteType.isLocallyNoetherian ((U.row (idx s)).π n trivial)
    exact isNoetherian_open_of_compact ((rowPart h s).part n trivial)
      ((h (n + 1)).compact n (Nat.lt_succ_self n) s)
  map := rowMap h
  map_id := rowMap_id h
  map_comp := rowMap_comp h
  inclusion := rowInclusion h
  isOpenImmersion _ _ := inferInstance
  naturality a n := rowMap_naturality h a n

/-- Prescribed compact vertex sets can be retained. -/
theorem exists_refinement_containing (hb : NoetherianLevels X) (seed : Sets U 0 N)
    (hc : ∀ s, IsCompact (seed s)) :
    ∃ R : Refinement U N, ∀ s, seed s ⊆ Set.range ((R.inclusion s).app 0 trivial) := by
  obtain ⟨V, h, hv⟩ := exists_family hb seed hc
  refine ⟨refinement h hb, fun s => ?_⟩
  change seed s ⊆ Set.range ((rowPart h s).part 0 trivial).ι
  rw [Scheme.Opens.range_ι]
  exact hv s

/-- Noetherian open refinement in any fixed horizontal range. -/
theorem exists_refinement (hb : NoetherianLevels X) (U : SimplicialHypercover X) (N : ℕ) :
    Nonempty (Refinement U N) :=
  (exists_refinement_containing (U := U) (N := N) hb (fun _ => ∅)
    (fun _ => isCompact_empty)).nonempty

end EtaleHomotopy.BoundedRefinement
