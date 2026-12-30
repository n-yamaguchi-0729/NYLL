/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Refinement.Prescribed
public import Nyll.EtaleHomotopy.Hypercover.Relative

/-!
# Admissible lifts of geometric simplices

For an ordinary hypercover every lift is admissible. For a special map
into a rigid hypercover we require the image to be the distinguished lift
of its own boundary. Simultaneous treatment of these cases gives both
refinement steps of Friedlander's proof of Proposition 4.5.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace Refinement

variable {P : PointFamily.{u}} {X Y : Scheme.{u}}

/-- A condition on geometric simplices which permits filling every geometric boundary
and is stable under degeneracies. -/
structure Marking (P : PointFamily.{u}) (V : EtaleDiagram Y allDegrees) where
  /-- The permitted geometric simplices in each degree. -/
  ok (n : ℕ) {i : P.ι} : (P.spec i ⟶ V.obj n trivial) → Prop
  /-- Every geometric boundary admits a permitted filler. -/
  fill (n : ℕ) {i : P.ι} (x : P.spec i ⟶ (V.prior n trivial).matching) :
    ∃ y : P.spec i ⟶ V.obj n trivial, y ≫ V.comparison n trivial = x ∧ ok n y
  /-- Degeneracies of permitted simplices are permitted. -/
  degeneracy : ∀ {n m : ℕ} (a : ⦋n⦌ ⟶ ⦋m⦌) [Epi a] {i : P.ι}
    (y : P.spec i ⟶ V.obj m trivial), ok m y → ok n (y ≫ V.map a trivial trivial)

namespace Marking

/-- No restriction on the possible fillers in a hypercover. -/
def unrestricted (P : PointFamily.{u}) (V : Hypercover Y) : Marking P V.toEtaleDiagram where
  ok _ {_} _ := True
  fill n {_} x := by
    have := V.surjective n
    obtain ⟨y, hy⟩ := exists_geometric_lift (V.comparison n trivial) x
    exact ⟨y, hy, trivial⟩
  degeneracy := by
    intros
    trivial

/-- For a special map, require that the projected simplex be the marked lift of
its own boundary. -/
def ofSpecial {V : EtaleDiagram Y allDegrees} {R : RigidHypercover P X} {f : Y ⟶ X}
    (h : V.Hom R.toEtaleDiagram f) (hs : h.IsSpecial) (hr : R.Pointed) :
    Marking P V where
  ok n {_} y := y ≫ h.app n trivial =
    (R.cover n trivial).lift (y ≫ h.app n trivial ≫ R.comparison n trivial)
  fill n {_} x := by
    let b := x ≫ (h.prior n trivial).matchingMap
    obtain ⟨y, hy, he⟩ := hs.exists_lift x ((R.cover n trivial).lift b)
      ((R.cover n trivial).lift_comp b).symm
    refine ⟨y, hy, ?_⟩
    rw [← Category.assoc, he, RigidCover.lift_comp]
  degeneracy := by
    intro n m a _ i y hy
    rw [Category.assoc, Category.assoc, h.naturality, h.naturality_assoc,
      ← Category.assoc y (h.app m trivial), ← Category.assoc y (h.app m trivial), hy]
    exact hr a trivial trivial _

variable {V : EtaleDiagram Y allDegrees} {f : X ⟶ Y}

/-- A morphism out of a rigid hypercover sends its distinguished points to
permitted geometric simplices. -/
def Respects (A : Marking P V) {U : RigidHypercover P X}
    (φ : U.toEtaleDiagram.Hom V f) : Prop :=
  ∀ (n : ℕ) {i : P.ι} (x : P.spec i ⟶ (U.prior n trivial).matching),
    A.ok n ((U.cover n trivial).lift x ≫ φ.app n trivial)

/-- A relative refinement gives a rigid morphism into the specified target. -/
def rigidComposite {U : RigidHypercover P X} (φ : U.toEtaleDiagram.Hom V f)
    {Z : Scheme.{u}} {R : RigidHypercover P Z} {g : Y ⟶ Z}
    (h : V.Hom R.toEtaleDiagram g) (hs : h.IsSpecial) (hr : R.Pointed)
    (e : (ofSpecial h hs hr).Respects φ) : U.Hom R (f ≫ g) where
  toHom := φ.comp h
  preserves n _ := by
    intro i x
    have hh := e n x
    change (_ ≫ φ.app n trivial) ≫ h.app n trivial = (R.cover n trivial).lift
      ((_ ≫ φ.app n trivial) ≫ h.app n trivial ≫ R.comparison n trivial) at hh
    rw [Category.assoc, Category.assoc] at hh
    exact hh

end Marking

end Refinement

end EtaleHomotopy
