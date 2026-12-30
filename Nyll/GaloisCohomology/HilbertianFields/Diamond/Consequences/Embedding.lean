/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Diamond.Consequences.Weissauer
public import Nyll.GaloisCohomology.HilbertianFields.Diamond.Consequences.Transport

/-!
# Weissauer's theorem for embedded extensions

A common Galois ambient field lets us state the noncontainment
hypothesis for an arbitrary finite separable extension.
-/

@[expose] public section

noncomputable section

namespace HilbertianFields

open IntermediateField

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
variable {M L : Type*} [Field M] [Field L] [Algebra K M] [Algebra M Ω] [IsScalarTower K M Ω]
  [Algebra M L] [FiniteDimensional M L] [Algebra.IsSeparable M L]

/-- A finite separable extension of `M` embedded outside a Galois overfield
of `M` is Hilbertian. -/
theorem IsHilbertian.weissauer_of_embedding (hK : IsHilbertian K)
    (N : IntermediateField K Ω) [IsGalois K N] (h : (IsScalarTower.toAlgHom K M Ω).fieldRange ≤ N)
    (f : L →ₐ[M] Ω) (hf : ¬ f.fieldRange.restrictScalars K ≤ N) : IsHilbertian L := by
  classical
  let i := IsScalarTower.toAlgHom K M Ω
  obtain ⟨x, hx⟩ := Field.exists_primitive_element M L
  have he : f.fieldRange.restrictScalars K = i.fieldRange ⊔ adjoin K {f x} := by
    rw [AlgHom.fieldRange_eq_map, ← hx, adjoin_map, Set.image_singleton,
      restrictScalars_adjoin_of_algEquiv i.equivFieldRange (funext fun _ ↦ rfl),
      restrictScalars_adjoin_eq_sup]
  have hr := hK.weissauer_finset i.fieldRange N _ h {f x} (by
    rw [Finset.coe_singleton]
    exact he) hf
  exact hr.ringEquiv f.equivFieldRange.symm.toRingEquiv

/-- Weissauer's theorem for an arbitrary finite separable extension
embedded outside the normal closure of the lower field. -/
theorem IsHilbertian.weissauer_of_not_le_normalClosure (hK : IsHilbertian K)
    (f : L →ₐ[M] Ω) (hf : ¬ f.fieldRange.restrictScalars K ≤ normalClosure K M Ω) :
    IsHilbertian L :=
  hK.weissauer_of_embedding (normalClosure K M Ω)
    (IsScalarTower.toAlgHom K M Ω).fieldRange_le_normalClosure f hf

end HilbertianFields
