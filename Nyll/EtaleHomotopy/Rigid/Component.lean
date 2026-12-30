/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Separation.Connected

/-!
# Connected components of locally noetherian schemes

Friedlander, *Étale Homotopy of Simplicial Schemes*, pp. 33–34.
A noetherian affine open has finitely many irreducible components and
hence finitely many connected components. Their images give a basis of
connected open neighborhoods for a locally noetherian scheme.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

open TopologicalSpace

/-- There are only finitely many connected components of a noetherian space. -/
theorem finite_connectedComponents_of_noetherian (A : Type*) [TopologicalSpace A]
    [NoetherianSpace A] : Finite (ConnectedComponents A) := by
  have : Finite (irreducibleComponents A) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  choose r hr using (ConnectedComponents.surjective_coe (α := A))
  let f (i : ConnectedComponents A) : irreducibleComponents A :=
    ⟨irreducibleComponent (r i), irreducibleComponent_mem_irreducibleComponents _⟩
  apply Finite.of_injective f
  intro i j hij
  have hmem : r j ∈ irreducibleComponent (r i) := by
    rw [show irreducibleComponent (r i) = irreducibleComponent (r j) from congrArg Subtype.val hij]
    exact mem_irreducibleComponent
  rw [← hr i, ← hr j, ConnectedComponents.coe_eq_coe]
  exact connectedComponent_eq
    (isIrreducible_irreducibleComponent.isConnected.isPreconnected.subset_connectedComponent
      mem_irreducibleComponent hmem)

private theorem isOpen_component_of_noetherian {A : Type*} [TopologicalSpace A]
    [NoetherianSpace A] (a : A) : IsOpen (connectedComponent a) := by
  have := finite_connectedComponents_of_noetherian A
  exact ConnectedComponents.discreteTopology_iff.mp inferInstance a

/-- A locally noetherian scheme is locally connected. -/
theorem locallyConnectedSpace_of_isLocallyNoetherian (X : Scheme.{u})
    [IsLocallyNoetherian X] : LocallyConnectedSpace X := by
  apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
  intro x U hx
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ := X.isBasis_affineOpens.mem_nhds_iff.mp hx
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have hV' := noetherianSpace_of_isAffineOpen V hV
  let v : V := ⟨x, hxV⟩
  have ho := @isOpen_component_of_noetherian _ _ hV' v
  refine ⟨Subtype.val '' connectedComponent v, ?_, V.isOpen.isOpenMap_subtypeVal _ ho,
    ⟨v, mem_connectedComponent, rfl⟩,
    isConnected_connectedComponent.image _ continuous_subtypeVal.continuousOn⟩
  rintro _ ⟨y, _, rfl⟩
  exact hVU y.property

variable {X T : Scheme.{u}} [IsLocallyNoetherian X]

/-- The open subscheme consisting of the connected component through a given point. -/
def componentOpen (x : X) : X.Opens :=
  have := locallyConnectedSpace_of_isLocallyNoetherian X
  ⟨connectedComponent x, isOpen_connectedComponent⟩

/-- The component as an open subscheme is connected. -/
instance componentOpen_connectedSpace (x : X) : ConnectedSpace (componentOpen x : Scheme.{u}) :=
  isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := x))

/-- The component inclusion is also a closed immersion. -/
instance componentOpen_isClosedImmersion (x : X) : IsClosedImmersion (componentOpen x).ι := by
  apply IsClosedImmersion.of_isPreimmersion
  rw [Scheme.Opens.range_ι]
  exact isClosed_connectedComponent

/-- Equality of component labels is the membership test for the corresponding open. -/
theorem mem_componentOpen_iff {x y : X} :
    y ∈ componentOpen x ↔ ConnectedComponents.mk y = ConnectedComponents.mk x := by
  rw [ConnectedComponents.coe_eq_coe, connectedComponent_eq_iff_mem]
  rfl

/-- A map from a preconnected scheme factors through any component it meets. -/
def liftToComponent [PreconnectedSpace T] (f : T ⟶ X) (x : X) (hx : x ∈ Set.range f) :
    T ⟶ (componentOpen x : Scheme.{u}) :=
  IsOpenImmersion.lift (componentOpen x).ι f (by
    rw [Scheme.Opens.range_ι]
    exact (isPreconnected_range f.continuous).subset_connectedComponent hx)

/-- Projection of the factorization through a connected component. -/
@[reassoc (attr := simp)]
theorem liftToComponent_ι [PreconnectedSpace T] (f : T ⟶ X) (x : X) (hx : x ∈ Set.range f) :
    liftToComponent f x hx ≫ (componentOpen x).ι = f :=
  IsOpenImmersion.lift_fac _ _ _

end EtaleHomotopy
