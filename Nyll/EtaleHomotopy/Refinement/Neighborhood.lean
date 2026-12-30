/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Refinement.MatchingRigidity

/-!
# Separated neighbourhoods for prescribed lifts

The étale map to be refined need not be separated. Away from prescribed
sections we take the connected component of an affine open. At a prescribed
section we keep an entire component of the base.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u v

namespace EtaleHomotopy

namespace Refinement

variable {P : PointFamily.{u}} {T M : Scheme.{u}} {p : T ⟶ M}

/-- A connected étale neighbourhood factoring through a fixed morphism,
with its lift of a given geometric point. -/
structure Neighborhood (p : T ⟶ M) (x : P.Point M) where
  /-- The connected neighbourhood. -/
  space : Scheme.{u}
  /-- Map into the target to be refined. -/
  map : space ⟶ T
  /-- Chosen geometric point. -/
  pt : P.spec x.1 ⟶ space
  /-- Its image in the base. -/
  w : pt ≫ map ≫ p = x.2
  /-- Connectedness of the chosen neighbourhood. -/
  connected : ConnectedSpace space
  /-- The neighbourhood is étale over the base. -/
  etale : Etale (map ≫ p)
  /-- The neighbourhood is separated over the base. -/
  separated : IsSeparated (map ≫ p)

attribute [instance] Neighborhood.connected

/-- A geometric point of a possibly nonseparated étale scheme lies on a connected,
separated étale neighbourhood in that scheme. -/
theorem exists_neighborhood [IsLocallyNoetherian M] [Etale p] (x : P.Point M)
    (t : P.spec x.1 ⟶ T) (ht : t ≫ p = x.2) :
    ∃ N : Neighborhood p x, N.pt ≫ N.map = t := by
  obtain ⟨i, y, hy⟩ := T.affineCover.exists_eq (t (P.pt x.1))
  let j := T.affineCover.f i
  obtain ⟨v, hv, _⟩ := PointFamily.exists_lift_at j t y hy
  have := LocallyOfFiniteType.isLocallyNoetherian (j ≫ p)
  let C := componentOpen (v (P.pt x.1))
  let s : P.spec x.1 ⟶ (C : Scheme.{u}) := liftToComponent v _ ⟨P.pt x.1, rfl⟩
  have hs : s ≫ C.ι = v := liftToComponent_ι _ _ _
  have hj : s ≫ C.ι ≫ j = t := by rw [← Category.assoc, hs, hv]
  have hs' : IsSeparated (j ≫ p) := by
    have : IsAffine (T.affineCover.X i) := inferInstance
    infer_instance
  refine ⟨⟨C, C.ι ≫ j, s, ?_, inferInstance, inferInstance, ?_⟩, hj⟩
  · rw [← Category.assoc, hj, ht]
  · rw [Category.assoc]
    infer_instance

/-- A family of maps into the étale scheme that must lift to the rigid refinement.
Each member is marked by a rigid covering of an auxiliary scheme. -/
structure Prescription (P : PointFamily.{u}) (p : T ⟶ M) (J : Type v) where
  /-- Bases of the prescribed rigid coverings. -/
  base : J → Scheme.{u}
  /-- Sources of the prescribed maps. -/
  source : J → Scheme.{u}
  /-- Structural maps of the rigid coverings. -/
  proj (j : J) : source j ⟶ base j
  /-- The rigid coverings specifying the points on each source. -/
  cover (j : J) : RigidCover P (proj j)
  /-- The maps to be lifted. -/
  map (j : J) : source j ⟶ T
  /-- The prescribed images in the total space coincide over any overlap. -/
  agree : ∀ (j k : J) {S : Scheme.{u}} (u : S ⟶ source j) (v : S ⟶ source k),
    u ≫ map j ≫ p = v ≫ map k ≫ p → u ≫ map j = v ≫ map k

namespace Prescription

variable {J : Type v} (D : Prescription P p J)

/-- At any marked point of a source the corresponding branch contains the entire
connected component of its image in the base. -/
def SpansComponents [IsLocallyNoetherian M] : Prop :=
  ∀ (j : J) {i : P.ι} (y : P.spec i ⟶ D.base j) (x : P.spec i ⟶ M),
    (D.cover j).lift y ≫ D.map j ≫ p = x →
      ∃ s : (componentOpen (x (P.pt i)) : Scheme.{u}) ⟶ D.source j,
        s ≫ D.map j ≫ p = (componentOpen (x (P.pt i))).ι

/-- A prescribed point in the base. -/
def Requested (x : P.Point M) : Prop :=
  ∃ (j : J) (y : P.spec x.1 ⟶ D.base j), (D.cover j).lift y ≫ D.map j ≫ p = x.2

/-- For a prescribed point the chosen neighbourhood must be a copy of its component,
and its map must come from one of the prescribed branches. -/
def Realizes (x : P.Point M) (N : Neighborhood p x) : Prop :=
  D.Requested x → IsOpenImmersion (N.map ≫ p) ∧
    Set.range (N.map ≫ p) = connectedComponent (P.image x) ∧
    ∃ (j : J) (u : N.space ⟶ D.source j), u ≫ D.map j = N.map

/-- Choose a separated neighbourhood satisfying a condition on its distinguished
lift, while keeping the prescribed branches. -/
theorem exists_valid [IsLocallyNoetherian M] [Etale p]
    (hd : D.SpansComponents) (ok : ∀ {i : P.ι}, (P.spec i ⟶ T) → Prop)
    (exists_lift : ∀ x : P.Point M, ∃ t : P.spec x.1 ⟶ T, t ≫ p = x.2 ∧ ok t)
    (valid : ∀ (j : J) {i : P.ι} (y : P.spec i ⟶ D.base j), ok ((D.cover j).lift y ≫ D.map j))
    (x : P.Point M) :
    ∃ N : Neighborhood p x, ok (N.pt ≫ N.map) ∧ D.Realizes x N := by
  by_cases hx : D.Requested x
  · obtain ⟨j, y, hy⟩ := hx
    obtain ⟨s, hs⟩ := hd j y x.2 hy
    let C := componentOpen (x.2 (P.pt x.1))
    let t : P.spec x.1 ⟶ (C : Scheme.{u}) := liftToComponent x.2 _ ⟨P.pt x.1, rfl⟩
    have ht : t ≫ C.ι = x.2 := liftToComponent_ι _ _ _
    have hw : (s ≫ D.map j) ≫ p = C.ι := (Category.assoc _ _ _).trans hs
    have e : t ≫ (s ≫ D.map j) ≫ p = x.2 := by rw [hw, ht]
    have hmap : t ≫ s ≫ D.map j = (D.cover j).lift y ≫ D.map j := by
      rw [← Category.assoc]
      refine D.agree j j _ _ ?_
      rw [Category.assoc, hs, ht, hy]
    refine ⟨⟨C, s ≫ D.map j, t, e, inferInstance,
      by rw [hw]; infer_instance, by rw [hw]; infer_instance⟩, ?_, ?_⟩
    · exact (congrArg ok hmap).mpr (valid j y)
    · intro _
      refine ⟨?_, ?_, j, s, rfl⟩
      · change IsOpenImmersion ((s ≫ D.map j) ≫ p)
        rw [hw]
        infer_instance
      · change Set.range ((s ≫ D.map j) ≫ p) = _
        rw [hw, Scheme.Opens.range_ι]
        rfl
  · obtain ⟨y, hy, hy'⟩ := exists_lift x
    obtain ⟨N, hN⟩ := exists_neighborhood x y hy
    exact ⟨N, (congrArg ok hN).mpr hy', fun h => (hx h).elim⟩

/-- Every prescribed branch lifts on the component of its distinguished point. -/
theorem lift_component {x : P.Point M} {N : Neighborhood p x} (hN : D.Realizes x N)
    (j : J) (y : P.spec x.1 ⟶ D.base j) (hy : (D.cover j).lift y ≫ D.map j ≫ p = x.2)
    {S : Scheme.{u}} [PreconnectedSpace S] (u : S ⟶ D.source j)
    (v : P.spec x.1 ⟶ S) (hv : v ≫ u = (D.cover j).lift y) :
    ∃ g : S ⟶ N.space, g ≫ N.map = u ≫ D.map j ∧ v ≫ g = N.pt := by
  obtain ⟨ho, hr, k, w, hw⟩ := hN ⟨j, y, hy⟩
  have e : v ≫ u ≫ D.map j ≫ p = x.2 := by rw [← Category.assoc, hv, hy]
  have inc : Set.range (u ≫ D.map j ≫ p) ⊆ Set.range (N.map ≫ p) := by
    rw [hr]
    refine (isPreconnected_range (u ≫ D.map j ≫ p).continuous).subset_connectedComponent ?_
    exact ⟨v (P.pt x.1), congrArg (fun f : P.spec x.1 ⟶ M => f (P.pt x.1)) e⟩
  let g := IsOpenImmersion.lift (N.map ≫ p) (u ≫ D.map j ≫ p) inc
  have hg : g ≫ N.map ≫ p = u ≫ D.map j ≫ p := IsOpenImmersion.lift_fac _ _ _
  refine ⟨g, ?_, ?_⟩
  · rw [← hw, ← Category.assoc]
    refine D.agree k j _ _ ?_
    rw [Category.assoc, ← Category.assoc w, hw, hg]
  · apply (cancel_mono (N.map ≫ p)).mp
    rw [Category.assoc, hg, e, N.w]

end Prescription

end Refinement

end EtaleHomotopy
