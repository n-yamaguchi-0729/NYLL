/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.FiniteH1ProperGenericFibre

/-! # Proper geometric generic H¹ for the specified Cartesian fibre -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace EtaleFundamentalGroups.Cohomology

universe u

/-- An actual Cartesian model of the geometric generic fibre of a smooth
proper family has the same prime-to-residue-characteristic H¹ lifting. -/
theorem constantFiniteH1Pullback_properComplete_generic_surjective_of_isPullback
    (R K L : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [HenselianLocalRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [IsSepClosed (IsLocalRing.ResidueField R)]
    [Field K] [Field L] [IsSepClosed L] [Algebra R K] [IsFractionRing R K]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p]
    {Y Z : Scheme.{u}} [ConnectedSpace Y] [ConnectedSpace Z]
    (f : Y ⟶ Spec (.of R)) [IsProper f] [Smooth f] [GeometricallyConnected f]
    (A : AddCommGrpCat.{u}) [Finite A] (hcop : Nat.Coprime p (Nat.card A))
    (z : Z ⟶ Y) (q : Z ⟶ Spec (.of L))
    (h : IsPullback z q f (Spec.algebraMap R L))
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ Z) :
    Function.Surjective (constantCohomologyPullback z A 1) := by
  let e := h.isoPullback
  let : ConnectedSpace (pullback f (Spec.algebraMap R L) : Scheme) :=
    e.hom.homeomorph.connectedSpace_iff.mp inferInstance
  have hGeneric :=
    constantFiniteH1Pullback_properComplete_geometricGenericFiber_surjective R K L p f A hcop
      (x ≫ e.hom)
  exact constantFiniteH1Pullback_surjective_of_iso_square e (Iso.refl Y) x A z
    (pullback.fst f (Spec.algebraMap R L))
    ((Category.comp_id z).trans h.isoPullback_hom_fst.symm) hGeneric

end EtaleFundamentalGroups.Cohomology
