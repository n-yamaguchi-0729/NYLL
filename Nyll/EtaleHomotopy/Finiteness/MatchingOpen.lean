/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.OpenPart

/-!
# The locus of boundaries in a family of open subschemes

A boundary belongs to the restricted matching scheme exactly when
each lower face lies in the corresponding open. This identifies the
image of the matching map without any assertion about limits of
underlying sets of scheme points.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy.EtaleDiagram

variable {X : Scheme.{u}} {n : ℕ} (U : EtaleDiagram X (belowDegree n))

/-- Boundaries all of whose faces are contained in the prescribed lower subsets. -/
def matchingRegion (A : ∀ m (hm : m < n), Set (U.obj m hm)) : Set U.matching :=
  ⋂ i : BoundaryIndex n, U.face i.opMap i.lt ⁻¹' A i.dim i.lt

theorem mem_matchingRegion {A : ∀ m (hm : m < n), Set (U.obj m hm)} {x : U.matching} :
    x ∈ U.matchingRegion A ↔
      ∀ (m : ℕ) (hm : m < n) (a : ⦋m⦌ ⟶ ⦋n⦌), U.face a hm x ∈ A m hm := by
  constructor
  · intro h m hm a
    exact Set.mem_iInter.mp h (BoundaryIndex.mk a hm)
  · intro h
    exact Set.mem_iInter.mpr fun i => h i.dim i.lt i.opMap

theorem open_matchingRegion {A : ∀ m (hm : m < n), Set (U.obj m hm)}
    (ho : ∀ m (hm : m < n), IsOpen (A m hm)) : IsOpen (U.matchingRegion A) :=
  isOpen_iInter_of_finite fun i => (ho _ _).preimage (U.face i.opMap i.lt).continuous

namespace OpenPart

variable {U} (A : U.OpenPart)

/-- The open of compatible boundaries in the original matching scheme. -/
def region : U.matching.Opens :=
  ⟨U.matchingRegion (fun m hm => A.part m hm),
    U.open_matchingRegion (fun _ _ => (A.part _ _).isOpen)⟩

theorem region_le {m : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (hm : m < n) :
    A.region ≤ U.face a hm ⁻¹ᵁ A.part m hm :=
  fun x h => (U.mem_matchingRegion (A := fun r hr => A.part r hr) (x := x)).mp h m hm a

/-- The universal family of boundaries restricted to the admissible locus. -/
def regionBoundary : A.diagram.Boundary (A.region.ι ≫ U.matchingπ) where
  app a hm := (U.face a hm).resLE _ _ (A.region_le a hm)
  w a hm := by
    change _ ≫ (A.part _ hm).ι ≫ U.π _ hm = _
    erw [Scheme.Hom.resLE_comp_ι_assoc, U.face_π]
  naturality a b hl hm := by
    apply (cancel_mono (A.part _ hl).ι).mp
    erw [Category.assoc, A.inclusion.naturality a hl hm, Scheme.Hom.resLE_comp_ι_assoc,
      U.face_map, Scheme.Hom.resLE_comp_ι]

theorem regionBoundary_inclusion :
    A.regionBoundary.lift ≫ A.inclusion.matchingMap = A.region.ι := by
  refine matching_ext ?_ fun {m} a hm => ?_
  · rw [Category.assoc, Hom.matchingMap_π, Category.comp_id, Boundary.lift_π]
  · rw [Category.assoc, Hom.matchingMap_face, Boundary.lift_face_assoc]
    exact Scheme.Hom.resLE_comp_ι _ (A.region_le a hm)

/-- The image of the restricted matching scheme is exactly the prescribed region. -/
theorem range_matchingMap : Set.range A.inclusion.matchingMap = (A.region : Set U.matching) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    apply (U.mem_matchingRegion (A := fun r hr => A.part r hr)
      (x := A.inclusion.matchingMap z)).mpr
    intro m hm a
    change (A.inclusion.matchingMap ≫ U.face a hm) z ∈ (A.part m hm : Set _)
    rw [Hom.matchingMap_face, ← Scheme.Opens.range_ι]
    exact ⟨A.diagram.face a hm z, rfl⟩
  · rw [← Scheme.Opens.range_ι, ← A.regionBoundary_inclusion]
    rintro _ ⟨z, rfl⟩
    exact ⟨A.regionBoundary.lift z, rfl⟩

theorem compact_region [AlgebraicGeometry.IsNoetherian X]
    (h : ∀ m (hm : m < n), AlgebraicGeometry.IsNoetherian (A.part m hm).toScheme) :
    IsCompact (A.region : Set U.matching) := by
  have := A.diagram.isNoetherian_matching h
  rw [← A.range_matchingMap]
  exact isCompact_range A.inclusion.matchingMap.continuous

end OpenPart

end EtaleHomotopy.EtaleDiagram
