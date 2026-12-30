/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Layer

/-!
# Rigid structure on the extension by one degree

A boundary coming from the old degrees is literally unchanged. The new
universal map is determined by its composites with all face projections
and its map to the base.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace RigidCover

variable {P : PointFamily.{u}} {S T X Y Z : Scheme.{u}}
  {p p' : S ⟶ X} {q : T ⟶ Y}

/-- Transport a rigid structure along equality of projections. -/
def changeProjection (a : RigidCover P p) (e : p = p') : RigidCover P p' :=
  e ▸ a

theorem preserves_changeProjection (a : RigidCover P p) (e : p = p') :
    a.Preserves (a.changeProjection e) (𝟙 S) := by
  subst p'
  exact a.preserves_id

theorem changeProjection_preserves (a : RigidCover P p) (e : p = p') :
    (a.changeProjection e).Preserves a (𝟙 S) := by
  subst p'
  exact a.preserves_id

theorem Preserves.trans_left {a : RigidCover P p} {b : RigidCover P q}
    {r : S ⟶ Z} {c : RigidCover P r} {g : S ⟶ T}
    (e : c.Preserves a (𝟙 S)) (hg : a.Preserves b g) : c.Preserves b g := by
  have h : c.Preserves b (𝟙 S ≫ g) := Preserves.comp e hg
  rwa [Category.id_comp] at h

theorem Preserves.trans_right {a : RigidCover P p} {b : RigidCover P q}
    {r : T ⟶ Z} {c : RigidCover P r} {g : S ⟶ T}
    (hg : a.Preserves b g) (e : b.Preserves c (𝟙 T)) : a.Preserves c g := by
  have h : a.Preserves c (g ≫ 𝟙 T) := Preserves.comp hg e
  rwa [Category.comp_id] at h

end RigidCover

namespace RigidDiagram.Layer

variable {P : PointFamily.{u}} {X : Scheme.{u}} {n k : ℕ}
  {U : RigidDiagram P X (belowDegree n)} (L : U.Layer) (h : U.Pointed)

/-- Restriction to all lower positions, computed from the upper endpoint. -/
def lower (s : Position n k) (i : ℕ) (hi : i < k) : Position n i :=
  match s with
  | .old hk => .old (Nat.lt_trans hi hk)
  | .top => .old hi

/-- The cone of restrictions of the scheme at `s`. -/
def boundary (s : Position n k) (t : ∀ i, belowDegree k i → Position n i) :
    (L.diagram h t).Boundary (L.structural s) where
  app a hi := L.action a (t _ hi) s
  w a hi := L.action_structural a (t _ hi) s
  naturality a b hi hj := L.action_comp h a b (t _ hi) (t _ hj) s

/-- The comparison map computed in the new degree equals the given projection. -/
theorem boundary_top : (L.boundary h .top (lower .top)).lift = L.p := by
  refine EtaleDiagram.matching_ext ?_ fun {m} a hm => ?_
  · exact EtaleDiagram.Boundary.lift_π _
  · exact EtaleDiagram.Boundary.lift_face _ a hm

/-- Rigid structure in a position with its canonical lower truncation. -/
def native (s : Position n k) : RigidCover P (L.boundary h s (lower s)).lift :=
  match s with
  | .old hi => U.cover _ hi
  | .top => L.cover.changeProjection (L.boundary_top h).symm

/-- Rigid structure for any equivalent choice of lower positions. -/
def actual (s : Position n k) (t : ∀ i, belowDegree k i → Position n i) :
    RigidCover P (L.boundary h s t).lift :=
  (Subsingleton.elim (lower s) t) ▸ L.native h s

theorem actual_preserves (s : Position n k) (t : ∀ i, belowDegree k i → Position n i) :
    (L.actual h s t).Preserves (L.rigid s) (𝟙 _) := by
  rw [Subsingleton.elim t (lower s)]
  cases s with
  | old hi => exact (U.cover _ hi).preserves_id
  | top => exact L.cover.changeProjection_preserves (L.boundary_top h).symm

theorem preserves_actual (s : Position n k) (t : ∀ i, belowDegree k i → Position n i) :
    (L.rigid s).Preserves (L.actual h s t) (𝟙 _) := by
  rw [Subsingleton.elim t (lower s)]
  cases s with
  | old hi => exact (U.cover _ hi).preserves_id
  | top => exact L.cover.preserves_changeProjection (L.boundary_top h).symm

/-- A rigid diagram on the indicated positions. -/
def assemble {I : ℕ → Prop} [Downward I] (s : ∀ m, I m → Position n m) :
    RigidDiagram P X I where
  toEtaleDiagram := L.diagram h s
  cover m hm := L.actual h (s m hm) (fun i hi => s i (Downward.lt hi hm))

theorem assemble_pointed {I : ℕ → Prop} [Downward I] (s : ∀ m, I m → Position n m) :
    (L.assemble h s).Pointed := by
  intro i j a _ hi hj
  exact RigidCover.Preserves.trans_right
    (RigidCover.Preserves.trans_left
      (L.actual_preserves h (s j hj) (fun m hm => s m (Downward.lt hm hj)))
      (L.action_preserves h a (s i hi) (s j hj)))
    (L.preserves_actual h (s i hi) (fun m hm => s m (Downward.lt hm hi)))

/-- Extension by the new rigid covering with its pointed degeneracies. -/
def extend : RigidDiagram P X (belowDegree (n + 1)) := L.assemble h position

theorem extend_pointed : (L.extend h).Pointed := L.assemble_pointed h position

/-- No choices made in the new degree change the old diagram. -/
theorem restrict_extend :
    (L.extend h).restrict (J := belowDegree n) (fun _ hi => Nat.lt_succ_of_lt hi) = U := by
  let s : ∀ m, belowDegree n m → Position n m := fun m hm => position m (Nat.lt_succ_of_lt hm)
  change L.assemble h s = U
  rw [Subsingleton.elim s (fun _ hm => .old hm)]
  rfl

end RigidDiagram.Layer

end EtaleHomotopy
