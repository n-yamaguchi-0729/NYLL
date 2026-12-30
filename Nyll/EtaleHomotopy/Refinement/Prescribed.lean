/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Refinement.Neighborhood

/-!
# Simultaneous rigid refinement with prescribed branches

The construction handles étale maps that are not separated. It also records
the pointed lifts of the prescribed sources, needed to form degeneracy
operators in higher degrees.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u v

namespace EtaleHomotopy

namespace Refinement

variable {P : PointFamily.{u}} {T M W : Scheme.{u}} {p : T ⟶ M} {J : Type v}

/-- The family of separated patches, one per geometric point of the base. -/
structure Patches (P : PointFamily.{u}) (p : T ⟶ M) where
  /-- The chosen neighbourhoods. -/
  atPoint : ∀ x : P.Point M, Neighborhood p x

namespace Patches

variable (A : Patches P p)

/-- The summands assembled into the rigid cover. -/
abbrev space (x : P.Point M) : Scheme.{u} := (A.atPoint x).space

/-- The structure maps of the summands. -/
def proj (x : P.Point M) : A.space x ⟶ M := (A.atPoint x).map ≫ p

instance (x : P.Point M) : Etale (A.proj x) := (A.atPoint x).etale
instance (x : P.Point M) : IsSeparated (A.proj x) := (A.atPoint x).separated

/-- The rigid covering with the given connected summands. -/
def cover : RigidCover P (Sigma.desc A.proj) :=
  RigidCover.ofPieces A.space A.proj (fun x => (A.atPoint x).pt) fun x => (A.atPoint x).w

/-- Comparison to the original étale scheme. -/
def map : ∐ A.space ⟶ T := Sigma.desc fun x => (A.atPoint x).map

@[reassoc (attr := simp)]
theorem ι_map (x : P.Point M) : Sigma.ι A.space x ≫ A.map = (A.atPoint x).map :=
  Sigma.ι_comp_desc _ _

@[reassoc (attr := simp)]
theorem map_p : A.map ≫ p = Sigma.desc A.proj := by
  apply Sigma.hom_ext
  intro x
  rw [A.ι_map_assoc, Sigma.ι_comp_desc]
  rfl

@[reassoc (attr := simp)]
theorem lift_map {i : P.ι} (x : P.spec i ⟶ M) :
    A.cover.lift x ≫ A.map = (A.atPoint ⟨i, x⟩).pt ≫ (A.atPoint ⟨i, x⟩).map :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (A.ι_map ⟨i, x⟩))

variable (D : Prescription P p J)

/-- The comparison factors on each connected component of a prescribed branch. -/
theorem lift_from_component (h : ∀ x, D.Realizes x (A.atPoint x)) (j : J)
    {i : P.ι} (y : P.spec i ⟶ D.base j) {S : Scheme.{u}} [PreconnectedSpace S]
    (u : S ⟶ D.source j) (v : P.spec i ⟶ S) (hv : v ≫ u = (D.cover j).lift y) :
    ∃ g : S ⟶ ∐ A.space, g ≫ A.map = u ≫ D.map j ∧
      v ≫ g = A.cover.lift ((D.cover j).lift y ≫ D.map j ≫ p) := by
  let x : P.Point M := ⟨i, (D.cover j).lift y ≫ D.map j ≫ p⟩
  obtain ⟨g, hg, hg'⟩ := D.lift_component (h x) j y rfl u v hv
  refine ⟨g ≫ Sigma.ι A.space x, ?_, ?_⟩
  · rw [Category.assoc, ι_map]
    exact hg
  · rw [← Category.assoc, hg']
    rfl

/-- The componentwise lifts glue over an entire prescribed source. -/
theorem lift_branch (h : ∀ x, D.Realizes x (A.atPoint x)) (j : J)
    [IsLocallyNoetherian (D.base j)] :
    ∃ u : D.source j ⟶ ∐ A.space, u ≫ A.map = D.map j ∧
      (D.cover j).IsMarkedLift A.cover (D.map j ≫ p) u := by
  have := (D.cover j).isLocallyNoetherian
  let m := (D.cover j).marked
  let C (z : P.Point (D.base j)) := componentOpen (P.image (m z))
  let t (z : P.Point (D.base j)) : P.spec z.1 ⟶ (C z : Scheme.{u}) :=
    liftToComponent (m z).2 _ ⟨P.pt z.1, rfl⟩
  have ht (z : P.Point (D.base j)) : t z ≫ (C z).ι = (D.cover j).lift z.2 :=
    liftToComponent_ι _ _ _
  choose g hg hg' using fun z : P.Point (D.base j) =>
    A.lift_from_component D h j z.2 (C z).ι (t z) (ht z)
  obtain ⟨hc⟩ := isColimit_components (fun z => P.image (m z)) (D.cover j).bijective
  let u := Cofan.IsColimit.desc hc g
  have hu (z : P.Point (D.base j)) : (C z).ι ≫ u = g z := Cofan.IsColimit.fac hc g z
  have e : u ≫ A.map = D.map j := by
    apply Cofan.IsColimit.hom_ext hc
    intro z
    change (C z).ι ≫ u ≫ A.map = (C z).ι ≫ D.map j
    rw [← Category.assoc, hu, hg]
  refine ⟨u, e, ?_, ?_⟩
  · rw [← A.map_p, ← Category.assoc, e]
  · intro i y
    let z : P.Point (D.base j) := ⟨i, y⟩
    exact (congrArg (· ≫ u) (ht z).symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (t z ≫ ·) (hu z)).trans (hg' z)))

end Patches

/-- Refine an étale scheme by a rigid cover with a prescribed class of distinguished
lifts, respecting all specified maps of marked schemes. -/
theorem Prescription.exists_refinement [IsLocallyNoetherian M] [Etale p]
    (D : Prescription P p J) (hD : ∀ j, IsLocallyNoetherian (D.base j))
    (hd : D.SpansComponents) (ok : ∀ {i : P.ι}, (P.spec i ⟶ T) → Prop)
    (exists_lift : ∀ x : P.Point M, ∃ t : P.spec x.1 ⟶ T, t ≫ p = x.2 ∧ ok t)
    (valid : ∀ (j : J) {i : P.ι} (y : P.spec i ⟶ D.base j), ok ((D.cover j).lift y ≫ D.map j)) :
    ∃ (W : Scheme.{u}) (r : W ⟶ M) (c : RigidCover P r) (g : W ⟶ T),
      g ≫ p = r ∧ (∀ {i : P.ι} (x : P.spec i ⟶ M), ok (c.lift x ≫ g)) ∧
      ∀ j, ∃ u : D.source j ⟶ W,
        u ≫ g = D.map j ∧ (D.cover j).IsMarkedLift c (D.map j ≫ p) u := by
  choose N hN hN' using D.exists_valid hd ok exists_lift valid
  let A : Patches P p := ⟨N⟩
  refine ⟨∐ A.space, Sigma.desc A.proj, A.cover, A.map, A.map_p, ?_, ?_⟩
  · intro i x
    rw [A.lift_map]
    exact hN ⟨i, x⟩
  · intro j
    have := hD j
    exact A.lift_branch D hN' j

end Refinement

end EtaleHomotopy
