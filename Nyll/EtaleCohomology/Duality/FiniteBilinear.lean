/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.FiniteLevelScalarApproximation

/-!
# Bilinearity of additive tests on finite cohomology

An additive pairing of groups at one fixed level is automatically
bilinear over the ℓ-adic integers. Only the approximation of a scalar
at that level matters.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry EtaleCohomology.Classical

namespace EtaleCohomology.Duality

variable {ℓ : ℕ} [Fact ℓ.Prime] {r a b c : ℕ} {X Y Z : Scheme.{u}}

/-- Equip a biadditive finite-level pairing with its ℓ-adic module structure. -/
def finiteBilinear (P : finiteLevelCohomology X ℓ r a →+
    finiteLevelCohomology Y ℓ r b →+ finiteLevelCohomology Z ℓ r c) :
    finiteLevelCohomology X ℓ r a →ₗ[ℤ_[ℓ]]
      finiteLevelCohomology Y ℓ r b →ₗ[ℤ_[ℓ]] finiteLevelCohomology Z ℓ r c where
  toFun x := {
    toFun := P x
    map_add' := map_add (P x)
    map_smul' := by
      intro d y
      rw [RingHom.id_apply, finiteLevelCohomology_smul_eq_appr,
        finiteLevelCohomology_smul_eq_appr, map_nsmul] }
  map_add' x z := by
    ext y
    exact DFunLike.congr_fun (map_add P x z) y
  map_smul' d x := by
    ext y
    change P (d • x) y = d • P x y
    rw [finiteLevelCohomology_smul_eq_appr, finiteLevelCohomology_smul_eq_appr, map_nsmul]
    rfl

/-- Put a pairing in auxiliary additive coordinates on the cohomology groups. -/
theorem exists_finiteBilinear {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : finiteLevelCohomology X ℓ r a ≃+ A) (g : finiteLevelCohomology Y ℓ r b ≃+ B)
    (h : finiteLevelCohomology Z ℓ r c ≃+ C) (Q : A →+ B →+ C) :
    ∃ P : finiteLevelCohomology X ℓ r a →ₗ[ℤ_[ℓ]]
        finiteLevelCohomology Y ℓ r b →ₗ[ℤ_[ℓ]] finiteLevelCohomology Z ℓ r c,
      ∀ x y, h (P x y) = Q (f x) (g y) := by
  let R : finiteLevelCohomology X ℓ r a →+
      finiteLevelCohomology Y ℓ r b →+ finiteLevelCohomology Z ℓ r c :=
    AddMonoidHom.mk' (fun x => h.symm.toAddMonoidHom.comp ((Q (f x)).comp g.toAddMonoidHom))
      (by
        intro x y
        ext t
        simp only [AddMonoidHom.comp_apply, map_add, AddMonoidHom.add_apply])
  exact ⟨finiteBilinear R, fun x y => h.apply_symm_apply (Q (f x) (g y))⟩

end EtaleCohomology.Duality
