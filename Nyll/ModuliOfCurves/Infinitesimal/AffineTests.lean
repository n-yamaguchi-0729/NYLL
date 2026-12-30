/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Infinitesimal.Coordinates
public import Mathlib.AlgebraicGeometry.Gluing

/-!
# Testing identities over affine patches

To compare morphisms on a scheme over a target, it suffices to test on
affine schemes mapping inside affine opens of the target. No affineness
assumption on the structure map is needed.
-/

@[expose] public section

namespace Nyll.ModuliOfCurves.Infinitesimal

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

theorem eq_of_affine_tests {X Y Z : Scheme.{u}} (q : Y ⟶ X) (a b : Y ⟶ Z)
    (h : ∀ (R : CommRingCat.{u}) (j : Spec R ⟶ Y) (U : X.affineOpens),
      (∀ x, (j ≫ q) x ∈ U.val) → j ≫ a = j ≫ b) : a = b := by
  apply Scheme.hom_ext_of_forall
  intro y
  obtain ⟨U, hU, hy, -⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (x := q y) (U := ⊤) (by trivial)
  obtain ⟨V, hV, hyV, hi⟩ :=
    Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens (x := y) (U := q ⁻¹ᵁ U) hy
  refine ⟨V, hyV, ?_⟩
  have he := h _ hV.fromSpec ⟨U, hU⟩ (fun t => hi (mem_fromSpec hV t))
  rw [← hV.isoSpec_hom_fromSpec, Category.assoc, Category.assoc, he]

end Nyll.ModuliOfCurves.Infinitesimal
