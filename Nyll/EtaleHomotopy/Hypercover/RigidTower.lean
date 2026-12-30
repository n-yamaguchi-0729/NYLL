/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Tower

/-!
# Gluing rigid coverings on a tower

The rigid structures are transported to the already glued diagram. In
particular the chosen points in the result agree with the original ones
under every finite truncation.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace RigidDiagram

variable {P : PointFamily.{u}} {X : Scheme.{u}} {n m : ℕ}

/-- A tower in which each finite stage truncates to its immediate predecessor. -/
structure Tower (P : PointFamily.{u}) (X : Scheme.{u}) where
  /-- The stage with degrees strictly below `n`. -/
  stage (n : ℕ) : RigidDiagram P X (belowDegree n)
  /-- Each stage extends the previous one. -/
  cut_succ (n : ℕ) : (stage (n + 1)).cut (Nat.le_succ n) = stage n

namespace Tower

variable (T : Tower P X)

theorem cut_eq (h : n ≤ m) : (T.stage m).cut h = T.stage n := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ k h ih =>
    change ((T.stage (k + 1)).cut (Nat.le_succ k)).cut h = T.stage n
    rw [T.cut_succ, ih]

/-- The underlying tower of augmented diagrams. -/
def diagram : EtaleDiagram.Tower X where
  stage n := (T.stage n).toEtaleDiagram
  restrict h := congrArg toEtaleDiagram (T.cut_eq h)

/-- A rigid structure on the first `k` levels of the glued diagram. -/
abbrev Covers (k : ℕ) :=
  ∀ i, i < k → RigidCover P (T.diagram.glue.comparison i (show allDegrees i from trivial))

/-- The finite diagram associated to a family of rigid structures. -/
def assemble (k : ℕ) (c : T.Covers k) : RigidDiagram P X (belowDegree k) where
  toEtaleDiagram := T.diagram.glue.restrict (fun _ _ => trivial)
  cover := c

private theorem exists_associated {I : ℕ → Prop} [Downward I] (A : EtaleDiagram X I)
    (B : RigidDiagram P X I) (e : A = B.toEtaleDiagram) :
    ∃ c : ∀ i (hi : I i), RigidCover P (A.comparison i hi),
      (⟨A, c⟩ : RigidDiagram P X I) = B := by
  subst A
  exact ⟨B.cover, rfl⟩

theorem exists_covers (k : ℕ) : ∃ c : T.Covers k, T.assemble k c = T.stage k :=
  exists_associated _ _ (T.diagram.restrict_glue k)

/-- Transport the supplied rigid structures to the actual objects of the glued diagram. -/
def covers (k : ℕ) : T.Covers k := (T.exists_covers k).choose

theorem assemble_covers (k : ℕ) : T.assemble k (T.covers k) = T.stage k :=
  (T.exists_covers k).choose_spec

theorem assemble_injective (k : ℕ) : Function.Injective (T.assemble k) := by
  intro c d e
  exact eq_of_heq (RigidDiagram.mk.inj e).2

theorem covers_eq (h : n ≤ m) : (fun i (hi : i < n) =>
    T.covers m i (lt_of_lt_of_le hi h)) = T.covers n := by
  apply T.assemble_injective n
  change (T.assemble m (T.covers m)).cut h = T.assemble n (T.covers n)
  rw [T.assemble_covers, T.assemble_covers, T.cut_eq]

/-- The rigid diagram specified by a tower of compatible truncations. -/
def glue : RigidDiagram P X allDegrees where
  toEtaleDiagram := T.diagram.glue
  cover i _ := T.covers (i + 1) i (Nat.lt_succ_self _)

theorem trunc_glue (k : ℕ) : T.glue.trunc k = T.stage k := by
  rw [← T.assemble_covers k]
  change T.assemble k (fun i _ => T.covers (i + 1) i (Nat.lt_succ_self _)) =
    T.assemble k (T.covers k)
  apply congrArg
  funext i hi
  exact (congrFun (congrFun (T.covers_eq (show i + 1 ≤ k from hi)) i) (Nat.lt_succ_self _)).symm

end Tower

end RigidDiagram

end EtaleHomotopy
