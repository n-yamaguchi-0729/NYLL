/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Refinement.Successor
public import Nyll.EtaleHomotopy.Hypercover.Family

/-!
# Gluing a tower of refinements with its ordinary comparison

The target may have many parallel morphisms. Compatibility is proved for
the actual maps chosen in the construction and is retained under transport
to the glued rigid diagram.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace Refinement

open RigidDiagram

variable {P : PointFamily.{u}} {X Y : Scheme.{u}} {n m : ℕ} {f : X ⟶ Y}
  {V : EtaleDiagram Y allDegrees} {A : Marking P V}

namespace Step

/-- Move the comparison to an equal model of the source. -/
def aligned (D : Step A f n) {U : RigidDiagram P X (belowDegree n)} (e : U = D.src) :
    U.toEtaleDiagram.Hom (V.prior n trivial) f :=
  e.symm ▸ D.hom

theorem aligned_valid (D : Step A f n) {U : RigidDiagram P X (belowDegree n)} (e : U = D.src)
    (m : ℕ) (hm : m < n) {i : P.ι} (x : P.spec i ⟶ (U.prior m hm).matching) :
    A.ok m ((U.cover m hm).lift x ≫ (D.aligned e).app m hm) := by
  subst U
  exact D.valid m hm x

theorem aligned_cut {D : Step A f n} {E : Step A f m} (h : n ≤ m) (c : E.cut h = D)
    {U : RigidDiagram P X (belowDegree m)} (e : U = E.src) (e' : U.cut h = D.src) :
    (E.aligned e).restrict (J := belowDegree n) (fun _ hi => lt_of_lt_of_le hi h) =
      D.aligned e' := by
  subst D
  subst U
  rfl

/-- The unique starting diagram and its comparison. -/
def empty (A : Marking P V) (f : X ⟶ Y) : Step A f 0 where
  src := RigidDiagram.empty P X
  pointed _ _ hi _ := (Nat.not_lt_zero _ hi).elim
  hom :=
    { app := fun _ hi => (Nat.not_lt_zero _ hi).elim
      w := fun _ hi => (Nat.not_lt_zero _ hi).elim
      naturality := fun _ hi _ => (Nat.not_lt_zero _ hi).elim }
  valid _ hi := (Nat.not_lt_zero _ hi).elim

end Step

/-- A tower of rigid refinements with compatible comparison maps. -/
structure System (A : Marking P V) (f : X ⟶ Y) where
  /-- The refined truncations. -/
  stage (n : ℕ) : Step A f n
  /-- Compatibility including the maps into the ordinary hypercover. -/
  cut_succ (n : ℕ) : (stage (n + 1)).cut (Nat.le_succ n) = stage n

namespace System

variable (S : System A f)

theorem cut_eq (h : n ≤ m) : (S.stage m).cut h = S.stage n := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ k h ih =>
    change ((S.stage (k + 1)).cut (Nat.le_succ k)).cut h = S.stage n
    rw [S.cut_succ, ih]

/-- The underlying compatible system of rigid diagrams. -/
def tower : RigidDiagram.Tower P X where
  stage n := (S.stage n).src
  cut_succ n := congrArg Step.src (S.cut_succ n)

/-- The glued rigid hypercover. -/
def src : RigidHypercover P X := S.tower.glue

theorem trunc_src (n : ℕ) : S.src.trunc n = (S.stage n).src :=
  S.tower.trunc_glue n

theorem pointed : S.src.Pointed := by
  refine pointed_iff_trunc.mpr fun n => ?_
  rw [S.trunc_src]
  exact (S.stage n).pointed

/-- Comparison at a finite stage, transported to the glued rigid hypercover. -/
def finiteMap (n : ℕ) : (S.src.trunc n).toEtaleDiagram.Hom (V.prior n trivial) f :=
  (S.stage n).aligned (S.trunc_src n)

theorem finiteMap_cut (h : n ≤ m) : (S.finiteMap m).restrict
    (J := belowDegree n) (fun _ hi => lt_of_lt_of_le hi h) = S.finiteMap n :=
  Step.aligned_cut h (S.cut_eq h) (S.trunc_src m) (S.trunc_src n)


/-- Degreewise component of the glued comparison. -/
def app (i : ℕ) : S.src.obj i trivial ⟶ V.obj i trivial :=
  (S.finiteMap (i + 1)).app i (Nat.lt_succ_self _)

theorem app_eq {i n : ℕ} (hi : i < n) : S.app i = (S.finiteMap n).app i hi :=
  (congrArg (fun φ => φ.app i (Nat.lt_succ_self _))
    (S.finiteMap_cut (show i + 1 ≤ n from hi))).symm

/-- The glued comparison. -/
def hom : S.src.toEtaleDiagram.Hom V f where
  app i _ := S.app i
  w i _ := (S.finiteMap (i + 1)).w i (Nat.lt_succ_self _)
  naturality {i j} a _ _ := by
    have hi : i < i + j + 1 := by omega
    have hj : j < i + j + 1 := by omega
    rw [S.app_eq hi, S.app_eq hj]
    exact (S.finiteMap (i + j + 1)).naturality a hi hj

theorem respects : A.Respects S.hom :=
  fun n {_} x => (S.stage (n + 1)).aligned_valid (S.trunc_src _) n (Nat.lt_succ_self _) x

/-- Inductively refine each matching cover, extending all previously chosen data. -/
def build (A : Marking P V) (f : X ⟶ Y) [IsLocallyNoetherian X] : System A f :=
  let stages := Nat.rec (motive := Step A f) (Step.empty A f)
    (fun _ D => (Classical.choice D.exists_extension).successor)
  { stage := stages
    cut_succ := fun n => (Classical.choice (stages n).exists_extension).cut_successor }

end System

theorem Marking.exists_refinement (A : Marking P V) (f : X ⟶ Y)
    [IsLocallyNoetherian X] :
    ∃ U : RigidHypercover P X, U.Pointed ∧
      ∃ φ : U.toEtaleDiagram.Hom V f, A.Respects φ :=
  let S := System.build A f
  ⟨S.src, S.pointed, S.hom, S.respects⟩

end Refinement

end EtaleHomotopy
