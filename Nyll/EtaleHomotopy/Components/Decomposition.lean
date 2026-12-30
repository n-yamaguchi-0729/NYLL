/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Components.Descent
public import Nyll.EtaleHomotopy.Pro.Simplicial.Components
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Decomposition of a simplicial scheme into open and closed pieces

All vertices of a simplex give the same component of the simplicial
scheme. The resulting label is compatible with all simplicial operators.
Local noetherianity in degree zero suffices for each label to cut out a
simplicial scheme which is open and closed in every degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable (X : SimplicialObject Scheme.{u})

/-- The component of any vertex of the simplex represented by a point. -/
def componentAt (s : SimplexCategoryᵒᵖ) (x : X.obj s) : (components.obj X).π₀ :=
  SSet.π₀.mk (vertexAt (X := components.obj X) (n := s.unop) (ConnectedComponents.mk x) 0)

/-- The label agrees with the class of a vertex in degree zero. -/
@[simp]
theorem componentAt_vertex (x : X _⦋0⦌) :
    componentAt X (op ⦋0⦌) x = componentOfVertex X x :=
  congrArg SSet.π₀.mk (vertexAt_zero (X := components.obj X) (ConnectedComponents.mk x))

/-- The label does not change under a simplicial operator. -/
@[simp]
theorem componentAt_map {s t : SimplexCategoryᵒᵖ} (a : s ⟶ t) (x : X.obj s) :
    componentAt X t (X.map a x) = componentAt X s x :=
  (π₀ConstEquiv (components.obj X) _ (𝟙 _)).naturality_apply a (ConnectedComponents.mk x)

variable [IsLocallyNoetherian (X _⦋0⦌)] (c : (components.obj X).π₀)

/-- Each label cuts out a clopen set in every degree. -/
theorem isClopen_componentAt (s : SimplexCategoryᵒᵖ) :
    IsClopen {x : X.obj s | componentAt X s x = c} := by
  have := locallyConnectedSpace_of_isLocallyNoetherian (X _⦋0⦌)
  have : DiscreteTopology (ConnectedComponents (X _⦋0⦌)) :=
    ConnectedComponents.discreteTopology_iff.mpr fun _ => isOpen_connectedComponent
  let S := {v : ConnectedComponents (X _⦋0⦌) | SSet.π₀.mk (X := components.obj X) v = c}
  have hS : IsClopen S := ⟨isClosed_discrete S, isOpen_discrete S⟩
  exact hS.preimage (ConnectedComponents.continuous_coe.comp
    (X.map (SimplexCategory.const ⦋0⦌ s.unop 0).op).continuous)

/-- The open of simplices with a fixed component label. -/
def componentOpenAt (s : SimplexCategoryᵒᵖ) : (X.obj s).Opens :=
  ⟨_, (isClopen_componentAt X c s).isOpen⟩

/-- Restriction of a simplicial operator to one component. -/
def componentOperator {s t : SimplexCategoryᵒᵖ} (a : s ⟶ t) :
    (componentOpenAt X c s : Scheme.{u}) ⟶ (componentOpenAt X c t : Scheme.{u}) :=
  IsOpenImmersion.lift (componentOpenAt X c t).ι ((componentOpenAt X c s).ι ≫ X.map a) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change componentAt X t (X.map a x.val) = c
    rw [componentAt_map]
    exact x.property)

@[reassoc]
theorem componentOperator_ι {s t : SimplexCategoryᵒᵖ} (a : s ⟶ t) :
    componentOperator X c a ≫ (componentOpenAt X c t).ι =
      (componentOpenAt X c s).ι ≫ X.map a :=
  IsOpenImmersion.lift_fac _ _ _

/-- The whole simplicial scheme on the selected component. -/
def componentScheme : SimplicialObject Scheme.{u} where
  obj s := componentOpenAt X c s
  map a := componentOperator X c a
  map_id s := by
    apply (cancel_mono (componentOpenAt X c s).ι).mp
    rw [componentOperator_ι, X.map_id, Category.comp_id, Category.id_comp]
  map_comp {s t r} a b := by
    apply (cancel_mono (componentOpenAt X c r).ι).mp
    rw [componentOperator_ι, X.map_comp, Category.assoc, componentOperator_ι,
      componentOperator_ι_assoc]

/-- The inclusion of one component into the simplicial scheme. -/
def componentInclusion : componentScheme X c ⟶ X where
  app s := (componentOpenAt X c s).ι
  naturality _ _ a := componentOperator_ι X c a

/-- Every component contains a vertex. -/
theorem componentScheme_nonempty : Nonempty (componentScheme X c _⦋0⦌) := by
  obtain ⟨x, hx⟩ := componentOfVertex_surjective X c
  exact ⟨(⟨x, (componentAt_vertex X x).trans hx⟩ : componentOpenAt X c (op ⦋0⦌))⟩

/-- On connected components the inclusion is constant with value the chosen label. -/
theorem mapπ₀_componentInclusion (d : (components.obj (componentScheme X c)).π₀) :
    SSet.mapπ₀ (components.map (componentInclusion X c)) d = c := by
  obtain ⟨x, rfl⟩ := componentOfVertex_surjective _ d
  rw [map_componentOfVertex, ← componentAt_vertex]
  exact (show componentOpenAt X c (op ⦋0⦌) from x).property

/-- The inclusions of the pieces form a coproduct cocone in simplicial schemes. -/
def componentColimit :
    IsColimit (Cofan.mk X (componentInclusion X)) := by
  refine evaluationJointlyReflectsColimits _ fun s => ?_
  refine (isColimitMapCoconeCofanMkEquiv _ _ _).symm ?_
  refine (nonempty_isColimit_cofanMk_of (fun c => (componentOpenAt X c s).ι) ?_ ?_).some
  · simp only [Scheme.Opens.opensRange_ι]
    apply top_le_iff.mp
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨componentAt X s x, rfl⟩
  · intro c d h
    change Disjoint (componentOpenAt X c s).ι.opensRange (componentOpenAt X d s).ι.opensRange
    rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
    apply TopologicalSpace.Opens.coe_disjoint.mp
    exact Set.disjoint_left.mpr fun x hx hy =>
      h ((show componentAt X s x = c from hx).symm.trans hy)

/-- The canonical decomposition of a simplicial scheme as a disjoint union. -/
def componentDecomposition : (∐ componentScheme X) ≅ X :=
  colimit.isoColimitCocone ⟨_, componentColimit X⟩

@[reassoc (attr := simp)]
theorem ι_componentDecomposition :
    Sigma.ι (componentScheme X) c ≫ (componentDecomposition X).hom = componentInclusion X c :=
  colimit.isoColimitCocone_ι_hom ⟨_, componentColimit X⟩ (Discrete.mk c)

end EtaleHomotopy
