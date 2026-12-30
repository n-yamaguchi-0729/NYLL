/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Refinement.Marking
public import Nyll.EtaleHomotopy.Refinement.Degenerate

/-!
# The prescribed branches in the relative matching scheme

For every surjection from the new ordinal, the corresponding lower degree
maps to the relative matching scheme. These branches agree on all overlaps
by uniqueness of degenerate simplices with a prescribed boundary.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace Refinement

/-- An operator determining a degeneracy into the new degree. -/
structure Degeneracy (n : ℕ) where
  /-- The lower degree. -/
  dim : ℕ
  /-- It is strictly lower. -/
  lt : dim < n
  /-- The surjection of finite ordinals. -/
  opMap : ⦋n⦌ ⟶ ⦋dim⦌
  /-- A degeneracy operator comes from an epimorphism. -/
  [epi : Epi opMap]

attribute [instance] Degeneracy.epi

variable {P : PointFamily.{u}} {X Y : Scheme.{u}} {n : ℕ} {f : X ⟶ Y}
  {V : EtaleDiagram Y allDegrees}

/-- A partial rigid refinement with specified map to a fixed diagram. -/
structure Step (A : Marking P V) (f : X ⟶ Y) (n : ℕ) where
  /-- The rigid refinement below degree `n`. -/
  src : RigidDiagram P X (belowDegree n)
  /-- Its vertical degeneracies are pointed. -/
  pointed : src.Pointed
  /-- The map already constructed. -/
  hom : src.toEtaleDiagram.Hom (V.prior n trivial) f
  /-- Its values on the marked points are permitted. -/
  valid : ∀ (m : ℕ) (hm : m < n) {i : P.ι} (x : P.spec i ⟶ (src.prior m hm).matching),
    A.ok m ((src.cover m hm).lift x ≫ hom.app m hm)

namespace Step

variable {A : Marking P V} (D : Step A f n)

/-- The next comparison must factor through this pullback. -/
abbrev target : Scheme.{u} := pullback D.hom.matchingMap (V.comparison n trivial)

/-- Projection to the matching scheme of the rigid truncation. -/
abbrev fst : D.target ⟶ D.src.matching := pullback.fst _ _

/-- Projection to the actual simplices of the given diagram. -/
abbrev snd : D.target ⟶ V.obj n trivial := pullback.snd _ _

@[reassoc]
theorem condition : D.fst ≫ D.hom.matchingMap = D.snd ≫ V.comparison n trivial :=
  pullback.condition

/-- A geometric boundary of the truncation always has an admissible image. -/
theorem exists_lift (x : P.Point D.src.matching) :
    ∃ t : P.spec x.1 ⟶ D.target, t ≫ D.fst = x.2 ∧ A.ok n (t ≫ D.snd) := by
  obtain ⟨y, hy, ha⟩ := A.fill n (x.2 ≫ D.hom.matchingMap)
  refine ⟨pullback.lift x.2 y hy.symm, pullback.lift_fst _ _ _, ?_⟩
  exact (congrArg (A.ok n) (pullback.lift_snd x.2 y hy.symm)).mpr ha

/-- The boundary of a prescribed degeneracy agrees with the induced boundary. -/
theorem branch_condition (a : Degeneracy n) :
    D.src.induced a.opMap a.lt ≫ D.hom.matchingMap =
      (D.hom.app a.dim a.lt ≫ V.map a.opMap trivial trivial) ≫ V.comparison n trivial := by
  refine EtaleDiagram.matching_ext ?_ fun {i} b hi => ?_
  · rw [Category.assoc, EtaleDiagram.Hom.matchingMap_π, D.src.induced_π_assoc]
    erw [Category.assoc, V.comparison_π, Category.assoc, V.map_π]
    exact (D.hom.w _ _).symm
  · rw [Category.assoc, EtaleDiagram.Hom.matchingMap_face, D.src.induced_face_assoc]
    erw [Category.assoc, V.comparison_face, Category.assoc, ← V.map_comp]
    exact D.hom.naturality (b ≫ a.opMap) hi a.lt

/-- The map into the relative matching scheme prescribed by a degeneracy. -/
def branch (a : Degeneracy n) : D.src.obj a.dim a.lt ⟶ D.target :=
  pullback.lift _ _ (D.branch_condition a)

@[reassoc (attr := simp)]
theorem branch_fst (a : Degeneracy n) :
    D.branch a ≫ D.fst = D.src.induced a.opMap a.lt := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem branch_snd (a : Degeneracy n) :
    D.branch a ≫ D.snd = D.hom.app a.dim a.lt ≫ V.map a.opMap trivial trivial :=
  pullback.lift_snd _ _ _

theorem branch_app (a : Degeneracy n) {S : Scheme.{u}} (u : S ⟶ D.src.obj a.dim a.lt) :
    (u ≫ D.branch a) ≫ D.snd =
      (show S ⟶ V.obj a.dim trivial from u ≫ D.hom.app a.dim a.lt) ≫
        V.map a.opMap trivial trivial := by
  rw [Category.assoc, D.branch_snd]
  exact (Category.assoc u (D.hom.app a.dim a.lt) (V.map a.opMap trivial trivial)).symm

theorem agree (a b : Degeneracy n) {S : Scheme.{u}}
    (u : S ⟶ D.src.obj a.dim a.lt) (v : S ⟶ D.src.obj b.dim b.lt)
    (h : u ≫ D.branch a ≫ D.fst = v ≫ D.branch b ≫ D.fst) :
    u ≫ D.branch a = v ≫ D.branch b := by
  apply pullback.hom_ext
  · exact (Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)
  · have e : ((u ≫ D.branch a) ≫ D.snd) ≫ V.comparison n trivial =
        ((v ≫ D.branch b) ≫ D.snd) ≫ V.comparison n trivial := by
      have e' := congrArg (· ≫ D.hom.matchingMap) h
      simp only [Category.assoc, ← D.condition] at e' ⊢
      exact e'
    change (u ≫ D.branch a) ≫ D.snd = (v ≫ D.branch b) ≫ D.snd
    rw [D.branch_app a u, D.branch_app b v] at e ⊢
    exact V.degenerate_ext a.opMap b.opMap a.lt b.lt _ _ e

/-- All degeneracy branches with their overlap compatibility. -/
def prescription : Prescription P D.fst (Degeneracy n) where
  base a := (D.src.prior a.dim a.lt).matching
  source a := D.src.obj a.dim a.lt
  proj a := D.src.comparison a.dim a.lt
  cover a := D.src.cover a.dim a.lt
  map := D.branch
  agree := D.agree

theorem spans [IsLocallyNoetherian X] : D.prescription.SpansComponents := by
  intro a i y x hy
  change (D.src.cover a.dim a.lt).lift y ≫ D.branch a ≫ D.fst = x at hy
  rw [D.branch_fst] at hy
  obtain ⟨z, hz⟩ := D.src.component_factors_induced a.opMap a.lt x _ hy
  refine ⟨z, ?_⟩
  change z ≫ D.branch a ≫ D.fst = _
  rw [D.branch_fst]
  exact hz

theorem branch_valid (a : Degeneracy n) {i : P.ι}
    (y : P.spec i ⟶ (D.src.prior a.dim a.lt).matching) :
    A.ok n (((D.src.cover a.dim a.lt).lift y ≫ D.branch a) ≫ D.snd) := by
  erw [Category.assoc, D.branch_snd, ← Category.assoc]
  exact A.degeneracy a.opMap _ (D.valid a.dim a.lt y)

end Step

end Refinement

end EtaleHomotopy
