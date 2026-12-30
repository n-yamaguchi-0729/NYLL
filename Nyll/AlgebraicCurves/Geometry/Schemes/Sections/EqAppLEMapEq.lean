/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverOf

import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import StacksFrontier.AlgebraicGeometry.Schemes.ZariskiAndSeparation.Separated

/-! # Compatible affine functions come from a single scalar -/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme

theorem exists_forall_eq_appLE_of_forall_map_eq_of_bijective
    {R : Type u} [CommRing R] {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of R))
    [QuasiCompact fX] [IsSeparated fX]
    (hX : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ fX.appTop).hom)
    (a : ∀ U : X.affineOpens, Γ(X, U.val))
    (ha : ∀ (U U' : X.affineOpens) (h : U'.val ≤ U.val),
      (X.presheaf.map (homOfLE h).op).hom (a U) = a U') :
    ∃ c : R, ∀ U : X.affineOpens,
      a U = (fX.appLE ⊤ U.val le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c) := by
  let D : X.affineOpens → X.Opens := Subtype.val
  have compat : TopCat.Presheaf.IsCompatible X.presheaf D a := by
    intro i j
    let W : X.affineOpens :=
      ⟨D i ⊓ D j, AlgebraicGeometry.isAffineOpen_inf_of_isSeparated fX i.property j.property⟩
    exact (ha i W inf_le_left).trans (ha j W inf_le_right).symm
  obtain ⟨s, hs, _⟩ := X.sheaf.existsUnique_gluing' D ⊤ (fun _ => homOfLE le_top)
    (iSup_affineOpens_eq_top X).ge a compat
  obtain ⟨c, rfl⟩ := hX.surjective s
  exact ⟨c, fun i => (hs i).symm⟩

end AlgebraicGeometry.Scheme
