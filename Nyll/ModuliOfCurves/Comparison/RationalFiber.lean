/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.ValuedPoints
public import Nyll.ModuliOfCurves.Comparison.GeometricTransport
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Rational and geometric fibers of finite étale maps

Over an algebraically closed field a point of the finite scheme-theoretic
fiber is a rational point. Identify the set-theoretic fiber of the map
on valued points with the finite set used by NYLL, compatibly with squares.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}} {r : X ⟶ Spec (.of k)}
  {s : Y ⟶ Spec (.of k)} {t : Z ⟶ Spec (.of k)}

namespace Point

variable (A : FiniteEtale X) (x : Point r)

/-- The map on rational points induced by the finite étale projection. -/
abbrev project (r : X ⟶ Spec (.of k)) (A : FiniteEtale X) :
    Point (A.hom ≫ r) → Point r :=
  push A.hom rfl

/-- A point of the ordinary fiber of the map on rational points. -/
abbrev Above := {y : Point (A.hom ≫ r) // project r A y = x}

theorem above_over (y : Above A x) : y.val.val ≫ A.hom = x.val :=
  congrArg Point.val y.property

/-- The corresponding section of the scheme-theoretic fiber. -/
def sectionOver (y : Above A x) : Spec (.of k) ⟶ pullback A.hom x.val :=
  pullback.lift y.val.val (𝟙 _) ((above_over A x y).trans (Category.id_comp _).symm)

theorem sectionOver_snd (y : Above A x) :
    sectionOver A x y ≫ pullback.snd A.hom x.val = 𝟙 _ :=
  pullback.lift_snd _ _ _

theorem sectionOver_fst (y : Above A x) :
    sectionOver A x y ≫ pullback.fst A.hom x.val = y.val.val :=
  pullback.lift_fst _ _ _

/-- A section of the scheme-theoretic fiber determines a point above the base point. -/
def sectionEquiv :
    Above A x ≃ {p : Spec (.of k) ⟶ pullback A.hom x.val // p ≫ pullback.snd _ _ = 𝟙 _} where
  toFun y := ⟨sectionOver A x y, sectionOver_snd A x y⟩
  invFun p := by
    have h : (p.val ≫ pullback.fst A.hom x.val) ≫ A.hom = x.val := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, p.property, Category.id_comp]
    exact ⟨⟨_, (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ r) h).trans x.over)⟩, Point.ext h⟩
  left_inv y := Subtype.ext (Point.ext (sectionOver_fst A x y))
  right_inv p := Subtype.ext (pullback.hom_ext (sectionOver_fst A x _)
    ((sectionOver_snd A x _).trans p.property.symm))

/-- Every point of a finite Jacobson space is closed. -/
theorem isClosed_singleton_of_finite_jacobson {T : Type u} [TopologicalSpace T] [Finite T]
    [JacobsonSpace T] (z : T) : IsClosed ({z} : Set T) := by
  have h : IsClosed (closedPoints T) := by
    rw [← Set.biUnion_of_singleton (closedPoints T)]
    exact (Set.toFinite _).isClosed_biUnion (fun _ hx => hx)
  by_contra hz
  obtain ⟨y, hy, hy'⟩ := nonempty_inter_closedPoints
    (show (closedPoints T)ᶜ.Nonempty from ⟨z, hz⟩) h.isOpen_compl.isLocallyClosed
  exact hy hy'

variable [IsAlgClosed k]

/-- Evaluate at the closed point of the base field to recover the actual
finite étale fiber functor, without a choice of a splitting of the cover. -/
def geometricFiber : Above A x ≃ (FiniteEtale.fiber x.val).obj A := by
  have hf : IsFinite (pullback.snd A.hom x.val) :=
    ((FiniteEtale.pullback x.val).obj A).prop.toIsFinite
  have hl : LocallyOfFiniteType (pullback.snd A.hom x.val) := inferInstance
  have : JacobsonSpace (show Scheme.{u} from pullback A.hom x.val) :=
    LocallyOfFiniteType.jacobsonSpace (pullback.snd A.hom x.val)
  have : Finite (show Scheme.{u} from pullback A.hom x.val) :=
    finite_of_isFinite_over_field k (pullback.snd A.hom x.val)
  let e : closedPoints (show Scheme.{u} from pullback A.hom x.val) ≃
      (show Scheme.{u} from pullback A.hom x.val) :=
    ⟨Subtype.val, fun z => ⟨z, isClosed_singleton_of_finite_jacobson z⟩, fun _ => rfl, fun _ => rfl⟩
  exact (sectionEquiv A x).trans ((pointEquivClosedPoint (pullback.snd A.hom x.val)).trans e)

theorem geometricFiber_apply (y : Above A x) :
    geometricFiber A x y = sectionOver A x y (IsLocalRing.closedPoint k) := rfl

end Point

end Nyll.ModuliOfCurves.Comparison
