/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Diamond.Consequences.Weissauer

/-!
# Composita with finite separable extensions

Fried–Jarden, Theorem 15.3.1(c). It suffices for the finite extension to
be outside the Galois extension, with no restriction on their intersection.
-/

@[expose] public section

noncomputable section

namespace HilbertianFields

open IntermediateField

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

/-- The compositum with a finite extension not contained in a Galois
extension of a Hilbertian field is Hilbertian. -/
theorem IsHilbertian.weissauer_sup_of_not_le (hK : IsHilbertian K)
    (N L : IntermediateField K Ω) [IsGalois K N] [FiniteDimensional K L]
    (hn : ¬ L ≤ N) : IsHilbertian ↥(N ⊔ L) := by
  obtain ⟨x, hx⟩ := Field.exists_primitive_element K L
  have he : K⟮x.val⟯ = L := by rw [← lift_adjoin_simple, hx, lift_top]
  have hxN : x.val ∉ N := fun h ↦ hn (he ▸ adjoin_simple_le_iff.mpr h)
  rw [← he, ← restrictScalars_adjoin_eq_sup]
  exact hK.weissauer_adjoin N N le_rfl hxN

/-- The compositum of a Galois extension with a nontrivial finite separable
extension meeting it in the ground field is Hilbertian. -/
theorem IsHilbertian.weissauer_compositum (hK : IsHilbertian K)
    (N L : IntermediateField K Ω) [IsGalois K N] [FiniteDimensional K L]
    (hL : L ≠ ⊥) (hinf : N ⊓ L = ⊥) : IsHilbertian ↥(N ⊔ L) :=
  hK.weissauer_sup_of_not_le N L fun h ↦
    hL ((inf_eq_right.mpr h).symm.trans hinf)

end HilbertianFields
