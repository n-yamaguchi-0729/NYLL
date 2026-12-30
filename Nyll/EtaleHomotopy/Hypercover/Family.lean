/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.LayerFamily
public import Nyll.EtaleHomotopy.Hypercover.RigidTower

/-!
# Universal families of rigid hypercovers

The empty family, a single target, and a pair of targets give the terminal
object, rigid base change, and common refinement. We first construct finite
stages of a universal family over the specified base maps and then glue them.
Only the source base of a universal lifting problem is required to be locally
noetherian.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u v

namespace EtaleHomotopy

namespace RigidDiagram

variable {P : PointFamily.{u}} {X : Scheme.{u}} {J : Type v}
  {Y : J → Scheme.{u}} {I : ℕ → Prop} [Downward I] {n : ℕ}
  {f : ∀ j, X ⟶ Y j}

/-- The universal object over prescribed maps to a family of pointed rigid diagrams.
Commutation with all projections follows from rigidity. -/
structure IsFamilyOver (U : RigidDiagram P X I) (B : ∀ j, RigidDiagram P (Y j) I)
    (f : ∀ j, X ⟶ Y j) : Prop where
  /-- The distinguished points are compatible with degeneracies. -/
  pointed : U.Pointed
  /-- The maps to the targets. -/
  proj (j : J) : Nonempty (U.Hom (B j) (f j))
  /-- Any other pointed cone over the prescribed composites has a map into the family. -/
  lift : ∀ {Z : Scheme.{u}} [IsLocallyNoetherian Z] (V : RigidDiagram P Z I) (_ : V.Pointed)
    (e : Z ⟶ X), (∀ j, Nonempty (V.Hom (B j) (e ≫ f j))) → Nonempty (V.Hom U e)

/-- The unique diagram over the empty set of degrees, up to its unique isomorphism. -/
def empty (P : PointFamily.{u}) (X : Scheme.{u}) : RigidDiagram P X (belowDegree 0) where
  toEtaleDiagram := EtaleDiagram.const X (belowDegree 0)
  cover _ hi := (Nat.not_lt_zero _ hi).elim

/-- Every base morphism has a lift on the empty truncations. -/
def emptyHom {Y : Scheme.{u}} (U : RigidDiagram P X (belowDegree 0))
    (V : RigidDiagram P Y (belowDegree 0)) (f : X ⟶ Y) : U.Hom V f where
  app _ hi := (Nat.not_lt_zero _ hi).elim
  w _ hi := (Nat.not_lt_zero _ hi).elim
  naturality _ hi _ := (Nat.not_lt_zero _ hi).elim
  preserves _ hi := (Nat.not_lt_zero _ hi).elim

theorem isFamilyOver_empty (B : ∀ j, RigidDiagram P (Y j) (belowDegree 0))
    (f : ∀ j, X ⟶ Y j) : (empty P X).IsFamilyOver B f where
  pointed _ _ hi _ := (Nat.not_lt_zero _ hi).elim
  proj _ := ⟨emptyHom _ _ _⟩
  lift _ _ _ _ := ⟨emptyHom _ _ _⟩

variable {U : RigidDiagram P X (belowDegree n)}
  {B : ∀ j, RigidDiagram P (Y j) (belowDegree (n + 1))}

/-- A universal family extends by a universal family of its matching covers. -/
theorem IsFamilyOver.extend (h : U.IsFamilyOver (fun j => (B j).init) f)
    (hb : ∀ j, (B j).Pointed) (φ : ∀ j, U.Hom (B j).init (f j)) (L : U.Layer)
    (g : ∀ j, L.obj ⟶ (B j).last)
    (hc : L.cover.IsFamilyOver (fun j => (B j).lastCover) (fun j => (φ j).matchingMap) g) :
    (L.extend h.pointed).IsFamilyOver B f where
  pointed := L.extend_pointed h.pointed
  proj j := by
    let a : L.MapOut (B j) (f j) := ⟨φ j, g j, hc.proj j⟩
    exact ⟨a.hom h.pointed (hb j)⟩
  lift := by
    intro Z _ A ha e he
    let β := fun j => Classical.choice (he j)
    obtain ⟨α⟩ := h.lift A.init (ha.cut (Nat.le_succ n)) e
      (fun j => ⟨(β j).cut (Nat.le_succ n)⟩)
    obtain ⟨k, ⟨hk, _⟩, _⟩ := hc.existsUnique_lift A.lastCover α.matchingMap
      (fun j => (β j).app n (Nat.lt_succ_self _))
      (fun j => layer_lift_condition (φ j) α (β j))
    let a : L.MapIn A e := ⟨α, k, hk⟩
    exact ⟨a.hom h.pointed ha⟩

/-- Choose a successor stage without changing any of the old rigid coverings. -/
theorem IsFamilyOver.exists_successor [Finite J] [IsLocallyNoetherian X]
    (h : U.IsFamilyOver (fun j => (B j).init) f) (hb : ∀ j, (B j).Pointed) :
    ∃ V : RigidDiagram P X (belowDegree (n + 1)), V.IsFamilyOver B f ∧ V.init = U := by
  let φ := fun j => Classical.choice (h.proj j)
  obtain ⟨L, g, hc⟩ := exists_layer_family (B := B) φ hb
  exact ⟨L.extend h.pointed, h.extend hb φ L g hc, L.restrict_extend h.pointed⟩

/-- The universal property passes to the glued rigid hypercover. -/
theorem isFamilyOver_of_trunc {U : RigidHypercover P X}
    {B : ∀ j, RigidHypercover P (Y j)}
    (h : ∀ n, (U.trunc n).IsFamilyOver (fun j => (B j).trunc n) f) :
    U.IsFamilyOver B f where
  pointed := pointed_iff_trunc.mpr (fun n => (h n).pointed)
  proj j := nonempty_hom_iff_trunc.mpr (fun n => (h n).proj j)
  lift := by
    intro Z _ V hv e he
    refine nonempty_hom_iff_trunc.mpr fun n => ?_
    exact (h n).lift (V.trunc n) (hv.trunc n) e
      (fun j => nonempty_hom_iff_trunc.mp (he j) n)

/-- A universal cone over a finite family of rigid hypercovers with the specified base.
This constructs the hypercover itself, including all degeneracies. -/
theorem exists_family_over [Finite J] [IsLocallyNoetherian X]
    (B : ∀ j, RigidHypercover P (Y j)) (hb : ∀ j, (B j).Pointed) (f : ∀ j, X ⟶ Y j) :
    ∃ U : RigidHypercover P X, U.IsFamilyOver B f := by
  let Stage (k : ℕ) := {V : RigidDiagram P X (belowDegree k) //
    V.IsFamilyOver (fun j => (B j).trunc k) f}
  have next (k : ℕ) (V : Stage k) : ∃ W : Stage (k + 1), W.val.init = V.val := by
    obtain ⟨W, hw, e⟩ := IsFamilyOver.exists_successor
      (B := fun j => (B j).trunc (k + 1)) V.property (fun j => Pointed.trunc (hb j) _)
    exact ⟨⟨W, hw⟩, e⟩
  let S : ∀ k, Stage k := Nat.rec (motive := Stage)
    ⟨empty P X, isFamilyOver_empty _ _⟩ (fun k V => (next k V).choose)
  let T : Tower P X :=
    { stage := fun k => (S k).val
      cut_succ := fun k => (next k (S k)).choose_spec }
  refine ⟨T.glue, isFamilyOver_of_trunc fun k => ?_⟩
  rw [T.trunc_glue]
  exact (S k).property

end RigidDiagram

end EtaleHomotopy
