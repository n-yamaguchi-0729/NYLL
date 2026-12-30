/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Truncation
public import Nyll.EtaleHomotopy.Hypercover.Extension

/-!
# The last face and degeneracy conditions on a truncation

The comparison map of the last degree detects equality of pointed lifts.
Equations on all lower simplices give the compatibility needed for such lifts.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace RigidDiagram

variable {P : PointFamily.{u}} {X Y : Scheme.{u}} {n m : ℕ} {f : X ⟶ Y}
  {U : RigidDiagram P X (belowDegree n)} {V : RigidDiagram P Y (belowDegree n)}
  {A : RigidDiagram P X (belowDegree (n + 1))}
  {B : RigidDiagram P Y (belowDegree (n + 1))}

/-- Remove the last degree. -/
abbrev init (A : RigidDiagram P X (belowDegree (n + 1))) : RigidDiagram P X (belowDegree n) :=
  A.cut (Nat.le_succ n)

/-- The last scheme of a nonempty truncation. -/
abbrev last (A : RigidDiagram P X (belowDegree (n + 1))) : Scheme.{u} :=
  A.obj n (Nat.lt_succ_self _)

/-- The comparison at the last degree. -/
abbrev lastProjection (A : RigidDiagram P X (belowDegree (n + 1))) :
    A.last ⟶ A.init.matching :=
  A.comparison n (Nat.lt_succ_self _)

/-- The rigid covering in the last degree. -/
abbrev lastCover (A : RigidDiagram P X (belowDegree (n + 1))) :
    RigidCover P A.lastProjection :=
  A.cover n (Nat.lt_succ_self _)

/-- A map of diagrams acts on the boundary induced by an operator out of the last simplex. -/
@[reassoc]
theorem Hom.induced_matchingMap (φ : U.Hom V f) (a : ⦋n⦌ ⟶ ⦋m⦌) (hm : m < n) :
    U.induced a hm ≫ φ.matchingMap = φ.app m hm ≫ V.induced a hm := by
  refine EtaleDiagram.matching_ext ?_ fun {i} b hi => ?_
  · rw [Category.assoc, EtaleDiagram.Hom.matchingMap_π, EtaleDiagram.induced_π_assoc,
      Category.assoc, EtaleDiagram.induced_π, φ.w]
  · rw [Category.assoc, EtaleDiagram.Hom.matchingMap_face, EtaleDiagram.induced_face_assoc,
      Category.assoc, EtaleDiagram.induced_face, φ.naturality]

/-- The boundary of the image of a lower degree simplex under an arbitrary operator. -/
@[reassoc]
theorem map_lastProjection (A : RigidDiagram P X (belowDegree (n + 1)))
    (a : ⦋n⦌ ⟶ ⦋m⦌) (hm : m < n) :
    A.map a (Nat.lt_succ_self _) (Nat.lt_succ_of_lt hm) ≫ A.lastProjection =
      A.init.induced a hm := by
  refine EtaleDiagram.matching_ext ?_ fun {i} b hi => ?_
  · erw [Category.assoc, EtaleDiagram.induced_π]
    exact (congrArg (A.map a (Nat.lt_succ_self _) (Nat.lt_succ_of_lt hm) ≫ ·)
      (A.comparison_π _ _)).trans (A.map_π _ _ _)
  · erw [Category.assoc, EtaleDiagram.induced_face]
    exact (congrArg (A.map a (Nat.lt_succ_self _) (Nat.lt_succ_of_lt hm) ≫ ·)
      (A.comparison_face _ b hi)).trans (A.map_comp b a _ _ _).symm

@[reassoc (attr := simp)]
theorem lastProjection_π (A : RigidDiagram P X (belowDegree (n + 1))) :
    A.lastProjection ≫ A.init.matchingπ = A.π n (Nat.lt_succ_self _) :=
  A.comparison_π _ _

@[reassoc (attr := simp)]
theorem lastProjection_face (A : RigidDiagram P X (belowDegree (n + 1)))
    (a : ⦋m⦌ ⟶ ⦋n⦌) (hm : m < n) :
    A.lastProjection ≫ A.init.face a hm =
      A.map a (Nat.lt_succ_of_lt hm) (Nat.lt_succ_self _) :=
  A.comparison_face _ _ _

end RigidDiagram

end EtaleHomotopy
