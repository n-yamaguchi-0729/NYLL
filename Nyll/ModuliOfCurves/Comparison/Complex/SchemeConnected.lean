/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.Complex.SchemeCurves
public import Nyll.SchemeTheory.LocalGeometry.CurveChain
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme

/-!
# Paths between complex points in one Zariski component
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open TopologicalSpace

namespace Point

variable {X : Scheme.{0}} {r : X ⟶ Spec (.of ℂ)}

/-- The underlying closed point of a complex point. -/
def closed [LocallyOfFiniteType r] (x : Point r) : closedPoints X :=
  pointEquivClosedPoint r ⟨x.val, x.over⟩

/-- Lift a complex point to a reduced closed subscheme containing its image. -/
private theorem lift_closed [LocallyOfFiniteType r] (Z : Closeds X) (x : Point r)
    (hx : x.closed.val ∈ Z) :
    let I := Scheme.IdealSheafData.vanishingIdeal Z
    ∃ y : Point (I.subschemeι ≫ r), push I.subschemeι rfl y = x := by
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  let z : I.subscheme := ⟨x.closed.val, hx⟩
  have hz : z ∈ closedPoints I.subscheme := by
    rw [← I.subschemeι.isClosedEmbedding.preimage_closedPoints]
    exact x.closed.property
  let q := I.subschemeι ≫ r
  let y : Point q := ⟨pointOfClosedPoint q z hz, pointOfClosedPoint_comp q z hz⟩
  refine ⟨y, Point.ext (ext_of_apply_closedPoint_eq r (push I.subschemeι rfl y).over x.over ?_)⟩
  exact congrArg I.subschemeι.base (pointOfClosedPoint_apply q z hz (IsLocalRing.closedPoint ℂ))

variable [IsAffine X] [LocallyOfFiniteType r]

private theorem joined_curve_step (x y : Point r) (Z : IrreducibleCloseds X)
    (hd : topologicalKrullDim (Z : Set X) = 1) (hx : x.closed.val ∈ Z) (hy : y.closed.val ∈ Z) :
    Joined x y := by
  let V : Closeds X := ⟨Z, Z.isClosed⟩
  let I := Scheme.IdealSheafData.vanishingIdeal V
  have : IsAffine I.subscheme := isAffine_of_isAffineHom I.subschemeι
  have : IsIntegral I.subscheme :=
    (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
      ⟨Subtype.irreducibleSpace Z.isIrreducible,
        Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _⟩
  obtain ⟨a, ha⟩ := lift_closed V x hx
  obtain ⟨b, hb⟩ := lift_closed V y hy
  have h := (joined_of_dimension_one (I.subschemeι ≫ r) hd a b).map
    (continuous_push I.subschemeι (s := r) rfl)
  exact ha ▸ hb ▸ h

/-- A connected affine complex scheme of finite type has path connected
complex points, with no reducedness or smoothness assumption. -/
theorem joined [PreconnectedSpace X] (x y : Point r) : Joined x y := by
  let z (c : closedPoints X) : Point r :=
    ⟨pointOfClosedPoint r c.val c.property, pointOfClosedPoint_comp r c.val c.property⟩
  have hc (c : closedPoints X) : (z c).closed = c :=
    (pointEquivClosedPoint r).apply_symm_apply c
  have he (p : Point r) : z p.closed = p :=
    Point.ext (congrArg Subtype.val ((pointEquivClosedPoint r).symm_apply_apply ⟨p.val, p.over⟩))
  suffices ∀ a b : closedPoints X, Joined (z a) (z b) by
    simpa only [he] using this x.closed y.closed
  intro a b
  have : QuasiCompact r := quasiCompact_of_compactSpace r
  induction eqvGen_closedPoints_curve r a b with
  | rel a b hab =>
    obtain ⟨Z, hd, ha, hb⟩ := hab
    apply joined_curve_step _ _ Z hd
    · rw [hc]; exact ha
    · rw [hc]; exact hb
  | refl a => exact Joined.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h k => exact h.trans k

/-- Points lying in the same Zariski component can be joined in the
strong topology. -/
theorem joined_of_component (x y : Point r)
    (h : y.closed.val ∈ connectedComponent x.closed.val) : Joined x y := by
  let Z : Closeds X := ⟨connectedComponent x.closed.val, isClosed_connectedComponent⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  have : IsAffine I.subscheme := isAffine_of_isAffineHom I.subschemeι
  have : PreconnectedSpace I.subscheme :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponent
  obtain ⟨a, ha⟩ := lift_closed Z x mem_connectedComponent
  obtain ⟨b, hb⟩ := lift_closed Z y h
  have j := (joined a b).map (continuous_push I.subschemeι (s := r) rfl)
  exact ha ▸ hb ▸ j

end Point

end Nyll.ModuliOfCurves.Comparison
