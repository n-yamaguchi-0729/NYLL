/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.FiniteH1ClosedFibreSurjectivity
public import Nyll.EtaleFundamentalGroups.Cohomology.FiniteH1IsomorphismPullback

/-! # Finite H¹ surjectivity on a geometric closed fibre given by its Cartesian square -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace EtaleFundamentalGroups.Cohomology

universe u

/-- The actual geometric closed-fibre map in a Cartesian square is surjective
on finite constant H¹ for a connected proper family over the complete local base. -/
theorem constantFiniteH1Pullback_properComplete_surjective_of_isPullback
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsSepClosed (IsLocalRing.ResidueField R)]
    {Y Z : Scheme.{u}} [ConnectedSpace Y] [ConnectedSpace Z]
    (f : Y ⟶ Spec (.of R)) [IsProper f]
    {k : Type u} [Field k] [IsSepClosed k]
    (ι : IsLocalRing.ResidueField R →+* k)
    (z : Z ⟶ Y) (q : Z ⟶ Spec (.of k))
    (h : IsPullback z q f
      (Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ Z)
    (A : AddCommGrpCat.{u}) [Finite A] :
    Function.Surjective (constantCohomologyPullback z A 1) := by
  let s := Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let e : Z ≅ pullback f s := h.isoPullback
  let : ConnectedSpace (pullback f s : Scheme) :=
    e.hom.homeomorph.connectedSpace_iff.mp inferInstance
  have hs := constantFiniteH1Pullback_properComplete_geometricClosedFiber_surjective
    (A := A) R f s ι rfl (x ≫ e.hom)
  exact constantFiniteH1Pullback_surjective_of_iso_square e (Iso.refl Y) x A z
    (pullback.fst f s) ((Category.comp_id z).trans h.isoPullback_hom_fst.symm) hs

end EtaleFundamentalGroups.Cohomology
