/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.SmoothCurveDifferentials
public import StacksFrontier.AlgebraicGeometry.Curves.SmoothVectorFields
public import StacksFrontier.AlgebraicGeometry.UnitsNormalProper.GlobalSections
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension

/-!
# Numerical obstruction to a marked infinitesimal automorphism

A nonzero vector field fixing `n` distinct labels forces `2g + n ≤ 2`.
The argument counts closed zeros via the cokernel of the map from
differentials to the structure sheaf (Stacks, Tags 0C1A and 0E67).
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves

open CategoryTheory AlgebraicGeometry Stacks.Curves

universe u

/-- The fixed-point bound for a smooth proper curve of arbitrary genus
over an algebraically closed field of any characteristic. -/
theorem two_mul_genus_add_le_two {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsCurve k p] [Smooth p] [IsProper p]
    (D : SheafDerivationOf p) (hD : D ≠ 0) {n : ℕ}
    (s : Fin n → X) (hs : Function.Injective s)
    (hfix : ∀ i, ∃ hx : IsClosed ({s i} : Set X), D.Fixes (s i) hx) :
    2 * genus p + n ≤ 2 := by
  have hdeg : invertibleCurveDegree k p (topologicalKrullDim_le_one_of_isCurve p)
      (Scheme.Hom.relativeDifferentials p) = 2 * (genus p : ℤ) - 2 := by
    have : IsProperVariety k p := ⟨⟩
    have : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr
        (Stacks.AlgebraicGeometry.UnitsNormalProper.bijective_structMap k p)
    let := AlgebraicGeometry.smoothOfRelativeDimension_one_of_isCurve k p
    let := Scheme.Hom.isFiniteLocallyFreeOfRank_one_relativeDifferentials p
    rw [invertibleCurveDegree_eq_curveDegree]
    exact curveDegree_relativeDifferentials_eq_two_mul_genus_sub_two p
  obtain ⟨hpos, hb⟩ := SheafDerivationOf.encard_setOf_fixes_le D hD
  have hsub : Set.range s ⊆ {x : X | ∃ hx : IsClosed ({x} : Set X), D.Fixes x hx} := by
    rintro _ ⟨i, rfl⟩
    exact hfix i
  have hle := (Set.encard_le_encard hsub).trans hb
  rw [hs.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin, hdeg] at hle
  rw [hdeg] at hpos
  have hn : n ≤ (-(2 * (genus p : ℤ) - 2)).toNat := by exact_mod_cast hle
  omega

end Nyll.ModuliOfCurves
