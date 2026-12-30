/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.Parity
public import Nyll.EtaleHomotopy.Finiteness.DiscreteCover
public import Nyll.EtaleHomotopy.Finiteness.Full
public import Mathlib.CategoryTheory.Limits.Final

/-!
# An obstruction to noetherian refinement

With levelwise noetherianity and rowwise hypercovers, the inclusion
in Friedlander, Proposition 7.1 need not be initial. Over any nonempty
noetherian scheme, tensor with the binary simplicial set and take the
Čech hypercover of the parity map. Any refinement must still cover
alternating words of every length. Its vertex scheme in bidegree
`(0,0)` therefore has infinitely many connected components.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace Parity

open DiscreteCover

variable (S : Scheme.{u})

/-- A simplicial scheme finite over `S` in each degree. -/
abbrev base := space S binary

/-- The base is noetherian in every degree. -/
theorem base_noetherian [AlgebraicGeometry.IsNoetherian S] : NoetherianLevels (base S) :=
  noetherian S binary

local instance (s : SimplexCategoryᵒᵖ) : Etale ((map S parity).app s) := etale S parity s

local instance (s : SimplexCategoryᵒᵖ) : Surjective ((map S parity).app s) :=
  DiscreteCover.surjective S parity s (surjective s)

/-- The Čech hypercover of the levelwise étale surjective parity map. -/
def cover : SimplicialHypercover (base S) :=
  SimplicialHypercover.cech (map S parity)

/-- The tautological projection to monotone words. -/
def toWords : (cover S).vertices ⟶ space S words :=
  SimplicialHypercover.cechVertex (map S parity)

@[reassoc]
theorem toWords_map : toWords S ≫ map S parity = (cover S).vertexMap :=
  SimplicialHypercover.cechVertex_p (map S parity)

variable {S} {V : SimplicialHypercover (base S)} (φ : V.Hom (cover S) (𝟙 _))

/-- A refinement induces a simplicial map from its vertex components to the words. -/
def refinementLabels : components.obj V.vertices ⟶ words :=
  components.map (φ.vertices ≫ toWords S) ≫ labels S words

theorem refinementLabels_parity :
    refinementLabels φ ≫ parity = components.map V.vertexMap ≫ labels S binary := by
  rw [refinementLabels, Category.assoc, ← map_labels, ← Category.assoc, ← components.map_comp,
    Category.assoc, toWords_map, φ.vertices_vertexMap, Category.comp_id]

include φ in
/-- Every refinement of the cover has infinitely many components in bidegree `(0,0)`. -/
theorem infinite_refinement_vertices [Nonempty S] :
    ¬ Finite (ConnectedComponents (V.vertices _⦋0⦌)) := by
  apply not_finite_vertices (refinementLabels φ)
  rw [refinementLabels_parity]
  exact fun n => surjective_labels V.vertexMap n inferInstance

include φ in
theorem not_noetherian [Nonempty S] : ¬ V.Noetherian :=
  fun h => infinite_refinement_vertices φ (h.vertices.finite_components (op ⦋0⦌))

/-- The obstruction persists after passing to homotopy classes. -/
theorem no_refinement [Nonempty S] (h : V.Noetherian) :
    IsEmpty (SimplicialHR.obj V ⟶ SimplicialHR.obj (cover S)) := by
  constructor
  intro f
  obtain ⟨φ, rfl⟩ := SimplicialHR.map_surjective V (cover S) f
  exact not_noetherian φ h

/-- The full subcategory of noetherian hypercovers fails initiality. -/
theorem not_initial (S : Scheme.{u}) [Nonempty S] :
    ¬ (noetherianHypercover (base S)).ι.Initial := by
  intro h
  obtain ⟨A⟩ := (inferInstance : Nonempty (CostructuredArrow
    (noetherianHypercover (base S)).ι (SimplicialHR.obj (cover S))))
  exact (no_refinement (V := A.left.obj.as) A.left.property).false A.hom

/-- A counterexample over every nonempty noetherian scheme. -/
theorem counterexample (S : Scheme.{u}) [Nonempty S] [AlgebraicGeometry.IsNoetherian S] :
    ∃ X : SimplicialObject Scheme.{u}, NoetherianLevels X ∧
      ¬ (noetherianHypercover X).ι.Initial :=
  ⟨base S, base_noetherian S, not_initial S⟩

/-- In every scheme universe there is a levelwise noetherian counterexample. -/
theorem exists_counterexample :
    ∃ X : SimplicialObject Scheme.{u}, NoetherianLevels X ∧
      ¬ (noetherianHypercover X).ι.Initial := by
  have : IsNoetherianRing (ULift.{u} ℚ) :=
    isNoetherianRing_of_ringEquiv ℚ ULift.ringEquiv.symm
  exact counterexample (Spec (CommRingCat.of (ULift.{u} ℚ)))

end Parity

end EtaleHomotopy
