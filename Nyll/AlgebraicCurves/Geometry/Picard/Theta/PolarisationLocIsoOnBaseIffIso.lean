/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationRosati

import StacksFrontier.AlgebraicGeometry.AffineBaseChangeIso.Corner

/-!
A local isomorphism over the spectrum of a local ring gives a global isomorphism.
-/

@[expose] public section

namespace AlgebraicGeometry.Polarisation

open CategoryTheory

theorem locIsoOnBase_iff_nonempty_iso_of_isLocalRing
    {S : Type} [CommRing S] [IsLocalRing S] {X : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of S)) (M
      M' : X.Modules) :
    LocIsoOnBase g M M' ↔ Nonempty (M ≅ M') := by
  constructor
  · intro h
    obtain ⟨U, hsU, ⟨e⟩⟩ := h (IsLocalRing.closedPoint S)
    have hU : U = ⊤ := (IsLocalRing.closedPoint_mem_iff U).mp hsU
    have hTop : IsIso (g ⁻¹ᵁ U).ι := by
      rw [hU, Scheme.Hom.preimage_top]
      exact (inferInstance : IsIso (Scheme.topIso X).hom)
    let F := Scheme.Modules.pullback (g ⁻¹ᵁ U).ι
    have : F.IsEquivalence := Stacks.AlgebraicGeometry.AffineBaseChangeIso.isEquivalence_pullback _
    exact ⟨F.preimageIso e⟩
  · intro h _
    exact ⟨⊤, trivial, h.map (Scheme.Modules.pullback (g ⁻¹ᵁ ⊤).ι).mapIso⟩

end AlgebraicGeometry.Polarisation
