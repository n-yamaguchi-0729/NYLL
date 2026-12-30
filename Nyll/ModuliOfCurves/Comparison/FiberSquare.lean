/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.RationalFiber

/-!
# Compatibility with squares on rational points

For a square of finite étale schemes the map on points above a chosen
base point agrees with the canonical map of the geometric fiber functors.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open Filter Set
open scoped Topology

universe u

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}} {r : X ⟶ Spec (.of k)}
  {s : Y ⟶ Spec (.of k)} {t : Z ⟶ Spec (.of k)}

namespace Point

variable {A : FiniteEtale X} {B : FiniteEtale Y} {f : X ⟶ Y} (hf : f ≫ s = r)
  {a : A.left ⟶ B.left} (h : a ≫ B.hom = A.hom ≫ f)

include hf h in
theorem over_field : a ≫ B.hom ≫ s = A.hom ≫ r :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s) h).trans
    ((Category.assoc _ _ _).trans (congrArg (A.hom ≫ ·) hf)))

theorem project_push (y : Point (A.hom ≫ r)) :
    project s B (push a (over_field (A := A) (B := B) hf h) y) =
      push f hf (project r A y) :=
  Point.ext ((Category.assoc _ _ _).trans
    ((congrArg (y.val ≫ ·) h).trans (Category.assoc _ _ _).symm))

variable {x : Point r} {z : Point s}

theorem sectionOver_natural (y : Above A x) (v : Above B z)
    (hval : y.val.val ≫ a = v.val.val)
    (w : Respects (A := A) (B := B) x.val z.val a) :
    sectionOver A x y ≫ (transport w).hom.left = sectionOver B z v := by
  refine pullback.hom_ext (f := B.hom) (g := z.val) ?_ ?_
  · erw [Category.assoc, transport_fst w, ← Category.assoc, sectionOver_fst A x y,
      sectionOver_fst B z v, hval]
  · erw [Category.assoc, transport_snd w, sectionOver_snd A x y, sectionOver_snd B z v]

/-- The square after identifying the ordinary and geometric fibers commutes. -/
theorem geometricFiber_natural [IsAlgClosed k] (y : Above A x) (v : Above B z)
    (hval : y.val.val ≫ a = v.val.val)
    (w : Respects (A := A) (B := B) x.val z.val a) :
    send w (geometricFiber A x y) = geometricFiber B z v :=
  congrArg (fun m : Spec (.of k) ⟶ pullback B.hom z.val => m (IsLocalRing.closedPoint k))
    (sectionOver_natural y v hval w)

end Point

end Nyll.ModuliOfCurves.Comparison
