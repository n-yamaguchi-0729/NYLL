/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.Continuation
public import Nyll.ModuliOfCurves.Comparison.Groups

/-!
# The Betti diagram of a family of affine charts

The diagram uses the strong topology on the actual field-valued points.
We construct the transport and hence the monodromy of all algebraic
covers along its paths and its changes of charts.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w

variable {k : Type u} [NormedField k] {D : Type w} [Category.{v} D]
  (q : D ⥤ Over (Spec (.of k)))

/-- The diagram of path groupoids obtained from the strong topology. -/
abbrev charts : D ⥤ Cat.{u, u} :=
  q ⋙ Point.functor k ⋙ FundamentalGroupoid.fundamentalGroupoidFunctor ⋙ Grpd.forgetToCat

/-- Underlying rational point of a chart. -/
abbrev chartPoint (d : D) (x : (charts q).obj d) : Point (q.obj d).hom :=
  (show FundamentalGroupoid (Point (q.obj d).hom) from x).as

/-- The path class of an arrow in a chart. -/
abbrev chartPath {d : D} {x y : (charts q).obj d} (p : x ⟶ y) :
    Path.Homotopic.Quotient (chartPoint q d x) (chartPoint q d y) := p

variable [ProperSpace k] [IsAlgClosed k] [∀ d, IsAffine (q.obj d).left]
  [∀ d, LocallyConnectedSpace (q.obj d).left]

/-- Canonical path transport for the diagram of affine charts. -/
def affineTransport : Transport (q ⋙ Over.forget _) (charts q) k where
  point d x := (chartPoint q d x).val
  over _ _ := rfl
  path {d _ _} p := Point.continuation (X := (q.obj d).left) (chartPath q p)
  path_id {d} x := by
    apply Iso.ext
    apply NatTrans.ext
    funext A
    exact congrArg Iso.hom (Point.move_refl (X := (q.obj d).left) A (chartPoint q d x))
  path_comp {d x y z} p t := by
    apply Iso.ext
    apply NatTrans.ext
    funext A
    exact congrArg Iso.hom (Point.move_trans (X := (q.obj d).left)
      A (chartPath q p) (chartPath q t))
  natural {d e} f {A B} a h {x y} p := by
    let b := (q.map f).left
    have hb : b ≫ (q.obj e).hom = (q.obj d).hom := Over.w _
    let c : C(Point (q.obj d).hom, Point (q.obj e).hom) :=
      ⟨Point.push b hb, Point.continuous_push _ _⟩
    have h' : a ≫ B.hom = A.hom ≫ b := h
    have ha := Point.over_field (A := A) (B := B) hb h'
    let l : C(Point (A.hom ≫ (q.obj d).hom), Point (B.hom ≫ (q.obj e).hom)) :=
      ⟨Point.push a ha, Point.continuous_push _ _⟩
    exact Point.move_square (X := (q.obj d).left) (Y := (q.obj e).left) (A := A) (B := B) c l
      (Point.project_push (A := A) (B := B) hb h') (a := a) (fun _ => rfl)
      (respects_of_square (A := A) (B := B) h' rfl)
      (respects_of_square (A := A) (B := B) h' rfl) (chartPath q p)

end Nyll.ModuliOfCurves.Comparison
