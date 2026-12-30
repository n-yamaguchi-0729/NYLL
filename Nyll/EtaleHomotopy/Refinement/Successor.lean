/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Refinement.Layer

/-!
# Extending the comparison with an ordinary hypercover

The prescribed degeneracy equations suffice for naturality at all operators.
In this construction the target need not be rigid. Its comparison map is
retained when passing to the next finite truncation.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace Refinement.Step

open RigidDiagram RigidDiagram.Layer

variable {P : PointFamily.{u}} {X Y : Scheme.{u}} {n m k : ℕ} {f : X ⟶ Y}
  {V : EtaleDiagram Y allDegrees} {A : Marking P V} {D : Step A f n}

/-- Truncate a partial refinement, keeping the comparison map. -/
def cut (D : Step A f n) (h : m ≤ n) : Step A f m where
  src := D.src.cut h
  pointed := Pointed.cut D.pointed h
  hom := D.hom.restrict (fun _ hi => lt_of_lt_of_le hi h)
  valid k hk := D.valid k (lt_of_lt_of_le hk h)

namespace Extension

variable (E : D.Extension)

/-- The top map lies over the map of the bases. -/
theorem top_π : E.top ≫ V.π n trivial = E.layer.p ≫ D.src.matchingπ ≫ f := by
  rw [← V.comparison_π n trivial, ← Category.assoc, E.square, Category.assoc,
    D.hom.matchingMap_π]

@[reassoc]
theorem down_app (a : ⦋m⦌ ⟶ ⦋n⦌) (hm : m < n) :
    E.layer.down a hm ≫ D.hom.app m hm = E.top ≫ V.map a trivial trivial := by
  rw [down, Category.assoc, ← EtaleDiagram.Hom.matchingMap_face,
    ← Category.assoc, ← E.square, Category.assoc]
  exact congrArg (E.top ≫ ·) (V.comparison_face trivial a hm)

@[reassoc]
theorem up_top (a : ⦋n⦌ ⟶ ⦋m⦌) (hm : m < n) :
    E.layer.up a hm ≫ E.top = D.hom.app m hm ≫ V.map a trivial trivial := by
  have hi := image_lt a hm
  rw [up, Category.assoc, E.degeneracy]
  erw [D.hom.naturality_assoc (image.ι a) hi hm]
  have e := V.map_comp (factorThruImage a) (image.ι a) trivial trivial trivial
  rw [image.fac] at e
  exact congrArg (D.hom.app m hm ≫ ·) e.symm

@[reassoc]
theorem endMap_top (a : ⦋n⦌ ⟶ ⦋n⦌) :
    E.layer.endMap a ≫ E.top = E.top ≫ V.map a trivial trivial := by
  by_cases e : a = 𝟙 _
  · rw [e, endMap_id, V.map_id, Category.id_comp, Category.comp_id]
  have hi := end_factor a e
  rw [E.layer.endMap_factor _ _ (image.fac a) hi, Category.assoc, E.up_top]
  erw [E.down_app_assoc (image.ι a) hi, Category.assoc, ← V.map_comp, image.fac]

/-- The old and new component maps, indexed by their positions. -/
def app {m : ℕ} (s : Position n m) : E.layer.level s ⟶ V.obj m trivial :=
  match s with
  | .old hi => D.hom.app _ hi
  | .top => E.top

theorem app_π (s : Position n m) :
    E.app s ≫ V.π m trivial = E.layer.structural s ≫ f := by
  cases s with
  | old hi => exact D.hom.w _ hi
  | top => exact E.top_π.trans (Category.assoc _ _ _).symm

theorem naturality (a : ⦋m⦌ ⟶ ⦋k⦌) (s : Position n m) (t : Position n k) :
    E.layer.action a s t ≫ E.app s = E.app t ≫ V.map a trivial trivial := by
  cases s <;> cases t
  · exact D.hom.naturality a ‹m < n› ‹k < n›
  · exact E.down_app a _
  · exact E.up_top a _
  · exact E.endMap_top a

theorem app_valid (s : Position n m) {i : P.ι} (x : P.spec i ⟶ E.layer.base s) :
    A.ok m ((E.layer.rigid s).lift x ≫ E.app s) := by
  cases s with
  | old hi => exact D.valid _ hi x
  | top => exact E.valid x

theorem actual_valid (s : Position n m) (t : ∀ k, belowDegree m k → Position n k)
    {i : P.ι} (x : P.spec i ⟶ (E.layer.diagram D.pointed t).matching) :
    A.ok m ((E.layer.actual D.pointed s t).lift x ≫ E.app s) := by
  have e := E.layer.actual_preserves D.pointed s t x
  rw [Category.comp_id] at e
  rw [e]
  exact E.app_valid s _

/-- Assemble the solution at any truncation of the enlarged set of positions. -/
def assemble (s : ∀ m, belowDegree k m → Position n m) : Step A f k where
  src := E.layer.assemble D.pointed s
  pointed := E.layer.assemble_pointed D.pointed s
  hom :=
    { app := fun m hm => E.app (s m hm)
      w := fun m hm => E.app_π (s m hm)
      naturality := fun a hi hj => E.naturality a (s _ hi) (s _ hj) }
  valid m hm := E.actual_valid (s m hm) (fun l hl => s l (Nat.lt_trans hl hm))

/-- One further degree of the refinement. -/
def successor : Step A f (n + 1) := E.assemble position

/-- The extension agrees with the previous stage including the morphism of diagrams. -/
theorem cut_successor : E.successor.cut (Nat.le_succ n) = D := by
  let s : ∀ m, belowDegree n m → Position n m := fun m hm => position m (Nat.lt_succ_of_lt hm)
  change E.assemble s = D
  rw [Subsingleton.elim s (fun _ hm => .old hm)]
  rfl

end Extension

end Refinement.Step

end EtaleHomotopy
