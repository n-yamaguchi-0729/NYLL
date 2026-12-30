/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Restrict
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationRosati


/-!
An isomorphism locally over the base pulls back along a commutative square.
-/

@[expose] public section

namespace AlgebraicGeometry.Polarisation

open CategoryTheory

universe u

theorem LocIsoOnBase.pullback_of_comp_eq
    {S S' : Type u} [CommRing S] [CommRing S'] {X Y : Scheme.{u}}
    {g : X ⟶ Spec (CommRingCat.of S)} (g' : Y ⟶ Spec (CommRingCat.of S')) (h : Y ⟶ X)
    (φ : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (comm : h ≫ g = g' ≫ φ)
    {M M' : X.Modules} (hM : LocIsoOnBase g M M') :
    LocIsoOnBase g' ((Scheme.Modules.pullback h).obj M) ((Scheme.Modules.pullback h).obj M') := by
  intro s'
  obtain ⟨U, hs, ⟨e⟩⟩ := hM (φ.base s')
  let V := g' ⁻¹ᵁ (φ ⁻¹ᵁ U)
  let W := g ⁻¹ᵁ U
  have hle : V ≤ h ⁻¹ᵁ W := by
    change g' ⁻¹ᵁ (φ ⁻¹ᵁ U) ≤ h ⁻¹ᵁ (g ⁻¹ᵁ U)
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, comm]
  let r := h.resLE W V hle
  let compare (L : X.Modules) :=
    Stacks.Cech.pullbackSquareIso W.ι h r V.ι (Scheme.Hom.resLE_comp_ι h _).symm L
  exact ⟨φ ⁻¹ᵁ U, hs, ⟨compare M ≪≫ (Scheme.Modules.pullback r).mapIso e ≪≫
    (compare M').symm⟩⟩

end AlgebraicGeometry.Polarisation
