/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.GeometricPoint
public import Nyll.EtaleHomotopy.Rigid.Component
public import Nyll.EtaleHomotopy.Components.Basic

/-!
# The components through the marked simplices

For a hypercover of a locally noetherian scheme, the connected components
through the marked simplices are open and closed. Pulling back those
opens gives an étale subscheme of each source level of a relative
hypercover. Only the target base needs to be locally noetherian here.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {y : T ⟶ Y} {f : X ⟶ Y}

/-- Open and closed immersions induce injections on connected components. -/
theorem injective_components_of_clopen (g : X ⟶ Y) [IsOpenImmersion g]
    (hg : IsClopen (Set.range g)) : Function.Injective (schemeComponents.map g) := by
  intro a b h
  obtain ⟨u, rfl⟩ := ConnectedComponents.surjective_coe (α := X) a
  obtain ⟨v, rfl⟩ := ConnectedComponents.surjective_coe (α := X) b
  change ConnectedComponents.mk (g u) = ConnectedComponents.mk (g v) at h
  have hc : _root_.IsPreconnected (g ⁻¹' connectedComponent (g v)) := by
    apply g.isOpenEmbedding.isInducing.isPreconnected_image.mp
    rw [Set.image_preimage_eq_of_subset (hg.connectedComponent_subset ⟨v, rfl⟩)]
    exact isPreconnected_connectedComponent
  exact ConnectedComponents.coe_eq_coe'.mpr
    (hc.subset_connectedComponent (show v ∈ _ from mem_connectedComponent)
      (ConnectedComponents.coe_eq_coe'.mp h))

variable [IsLocallyNoetherian Y]

namespace SpecialHypercover

variable (t : T) (V : SpecialHypercover y) (n : ℕ)

/-- The connected étale neighborhood in level n containing the marking. -/
def markedOpen : (V.cover.obj n trivial).Opens :=
  have := LocallyOfFiniteType.isLocallyNoetherian (V.cover.π n trivial)
  componentOpen (V.markedSimplex n t)

theorem mem_markedOpen_iff {z : V.cover.obj n trivial} :
    z ∈ V.markedOpen t n ↔
      ConnectedComponents.mk z = ConnectedComponents.mk (V.markedSimplex n t) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (V.cover.π n trivial)
  exact mem_componentOpen_iff

theorem isClopen_markedOpen :
    IsClopen (V.markedOpen t n : Set (V.cover.obj n trivial)) :=
  ⟨isClosed_connectedComponent, (V.markedOpen t n).isOpen⟩

instance : ConnectedSpace (V.markedOpen t n : Scheme.{u}) :=
  isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := V.markedSimplex n t))

end SpecialHypercover

namespace RelativeHypercover

variable (t : T) (U : RelativeHypercover x f) (n : ℕ)

/-- The components of the source over the marked target component. -/
def naiveOpen : (U.source.cover.obj n trivial).Opens :=
  U.map.app n trivial ⁻¹ᵁ U.target.markedOpen t n

theorem isClopen_naiveOpen :
    IsClopen (U.naiveOpen t n : Set (U.source.cover.obj n trivial)) :=
  (U.target.isClopen_markedOpen t n).preimage (U.map.app n trivial).continuous

theorem mem_naiveOpen_iff {z : U.source.cover.obj n trivial} :
    z ∈ U.naiveOpen t n ↔ ConnectedComponents.mk (U.map.app n trivial z) =
      ConnectedComponents.mk (U.target.markedSimplex n t) :=
  U.target.mem_markedOpen_iff t n

theorem components_naiveOpen_injective :
    Function.Injective (schemeComponents.map (U.naiveOpen t n).ι) := by
  apply injective_components_of_clopen
  rw [Scheme.Opens.range_ι]
  exact U.isClopen_naiveOpen t n

/-- The inclusion identifies precisely the required subset of components. -/
theorem mem_range_naiveOpen_iff (c : ConnectedComponents (U.source.cover.obj n trivial)) :
    c ∈ Set.range (schemeComponents.map (U.naiveOpen t n).ι) ↔
      schemeComponents.map (U.map.app n trivial) c =
        ConnectedComponents.mk (U.target.markedSimplex n t) := by
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe (α := (U.naiveOpen t n : Scheme.{u})) a
    exact (U.mem_naiveOpen_iff t n).mp z.property
  · obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe (α := U.source.cover.obj n trivial) c
    intro h
    exact ⟨ConnectedComponents.mk (⟨z, (U.mem_naiveOpen_iff t n).mpr h⟩ : U.naiveOpen t n), rfl⟩

end RelativeHypercover

end EtaleHomotopy
