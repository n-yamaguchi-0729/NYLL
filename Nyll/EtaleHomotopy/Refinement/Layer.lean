/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Refinement.Step

/-!
# Refining in a new degree

Rigid refinement of the relative matching scheme with all degenerate
branches prescribed provides the new rigid covering and its map to the
ordinary hypercover.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace Refinement.Step

open RigidDiagram RigidDiagram.Layer

variable {P : PointFamily.{u}} {X Y : Scheme.{u}} {n m : ℕ} {f : X ⟶ Y}
  {V : EtaleDiagram Y allDegrees} {A : Marking P V} (D : Step A f n)

/-- The extension data retaining the actual map to the ordinary diagram. -/
structure Extension where
  /-- The additional level and its operators. -/
  layer : D.src.Layer
  /-- The last component of the map to the given diagram. -/
  top : layer.obj ⟶ V.obj n trivial
  /-- Correct prescribed boundary. -/
  square : top ≫ V.comparison n trivial = layer.p ≫ D.hom.matchingMap
  /-- The new marked images satisfy the prescribed constraint. -/
  valid : ∀ {i : P.ι} (x : P.spec i ⟶ D.src.matching), A.ok n (layer.cover.lift x ≫ top)
  /-- Compatibility with every lower degeneracy. -/
  degeneracy : ∀ {m : ℕ} (a : ⦋n⦌ ⟶ ⦋m⦌) [Epi a] (hm : m < n),
    layer.degeneracy a hm ≫ top = D.hom.app m hm ≫ V.map a trivial trivial

/-- A set of simultaneous lifts of the prescribed branches gives the new layer. -/
def extensionOfLifts {W : Scheme.{u}} {p : W ⟶ D.src.matching} (c : RigidCover P p)
    (t : W ⟶ D.target) (ht : t ≫ D.fst = p)
    (hv : ∀ {i : P.ι} (x : P.spec i ⟶ D.src.matching), A.ok n ((c.lift x ≫ t) ≫ D.snd))
    (g : ∀ a : Degeneracy n, D.src.obj a.dim a.lt ⟶ W)
    (hg : ∀ a, g a ≫ t = D.branch a)
    (hm : ∀ a, (D.src.cover a.dim a.lt).IsMarkedLift c (D.branch a ≫ D.fst) (g a)) :
    D.Extension where
  layer :=
    { obj := W
      p := p
      cover := c
      degeneracy := fun {m} a _ hl => g ⟨m, hl, a⟩
      degeneracy_p := fun {m} a _ hl => (hm ⟨m, hl, a⟩).comm.trans (D.branch_fst _)
      preserves := by
        intro m a _ hl i y
        let b : Degeneracy n := ⟨m, hl, a⟩
        change (D.src.cover m hl).lift y ≫ g b =
          c.lift ((D.src.cover m hl).lift y ≫ g b ≫ p)
        rw [(hm b).comm]
        exact (hm b).lift_comp y }
  top := t ≫ D.snd
  square := by rw [Category.assoc, ← D.condition, ← Category.assoc, ht]
  valid x := by rw [← Category.assoc]; exact hv x
  degeneracy := by
    intro m a _ hl
    let b : Degeneracy n := ⟨m, hl, a⟩
    change g b ≫ t ≫ D.snd = _
    rw [← Category.assoc, hg, D.branch_snd]

/-- Existence of the next marked level, with all its required degeneracies. -/
theorem exists_extension [IsLocallyNoetherian X] : Nonempty D.Extension := by
  have hD (a : Degeneracy n) : IsLocallyNoetherian (D.prescription.base a) :=
    matching_locallyNoetherian (D.src.prior a.dim a.lt)
  obtain ⟨W, p, c, t, ht, hv, h⟩ := D.prescription.exists_refinement hD D.spans
    (fun z => A.ok n (z ≫ D.snd)) D.exists_lift D.branch_valid
  choose g hg hm using h
  exact ⟨D.extensionOfLifts c t ht hv g hg hm⟩

end Refinement.Step

end EtaleHomotopy
