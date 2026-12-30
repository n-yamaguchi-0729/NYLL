/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.LocalCohomologicalDimension

/-! # Coefficients on the actual finite fixed field of an open local subgroup -/

public section

namespace JannsenWingberg.Arithmetic

open ClassFieldTheory.Brauer ContRepresentation TopRep

/-- Pullback along a surjective group homomorphism preserves the coefficient action image. -/
theorem topRep_actionImage_res_eq_of_surjective {R G H : Type*}
    [CommRing R] [TopologicalSpace R] [Group G] [Group H]
    (f : H →* G) (hf : Function.Surjective f) (A : TopRep R G) :
    let _ : Module R A := A.hV2
    (TopRep.res f A).ρ.toRepresentation.asGroupHom.range =
      A.ρ.toRepresentation.asGroupHom.range := by
  let : Module R A := A.hV2
  let ρ := A.ρ.toRepresentation.asGroupHom
  have hρ : (TopRep.res f A).ρ.toRepresentation.asGroupHom = ρ.comp f :=
    MonoidHom.ext fun _ => Units.ext rfl
  change (TopRep.res f A).ρ.toRepresentation.asGroupHom.range = ρ.range
  rw [hρ, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr hf, Subgroup.map_top]

universe u

variable (K : Type u) [Field K]

local notation "Ω" => SeparableClosure K
local notation "Γ" => Gal(Ω/K)

/-- The canonical open-subgroup comparison acts on the original closure through the
actual equivalence of separable closures. -/
theorem exists_fixedFieldAbsoluteEquiv_commutes (U : OpenSubgroup Γ)
    (L : IntermediateField K Ω) [FiniteDimensional K L]
    (hFix : L.fixingSubgroup = U.toSubgroup) :
    letI : Algebra L (SeparableClosure L) := (separableClosure L (AlgebraicClosure L)).algebra
    ∃ j : Ω ≃ₐ[L] SeparableClosure L, ∀ (σ : Gal(SeparableClosure L/L)) (x : Ω),
      j ((fixedFieldAbsoluteEquiv K U L hFix σ : Γ) x) = σ (j x) := by
  let : Algebra L (SeparableClosure L) := (separableClosure L (AlgebraicClosure L)).algebra
  let : IsSepClosure L Ω := ⟨inferInstance, inferInstance⟩
  let j := IsSepClosure.equiv L Ω (SeparableClosure L)
  refine ⟨j, fun σ x => ?_⟩
  change j (embeddedAbsoluteRestrictionHom K L j σ x) = σ (j x)
  exact embeddedAbsoluteRestrictionHom_commutes K L j σ x

/-- The canonical fixed field of an open subgroup is finite and contains the original
primitive root fixed by that subgroup. -/
theorem openFixedField_finite_contains_primitiveRoot (U : OpenSubgroup Γ) {p : ℕ}
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ p) (hFixed : ∀ g : U, (g : Γ) ζ = ζ) :
    let L := IntermediateField.fixedField U.toSubgroup
    FiniteDimensional K L ∧ L.fixingSubgroup = U.toSubgroup ∧
      ∃ ζL : L, IsPrimitiveRoot ζL p ∧ (ζL : Ω) = ζ := by
  intro L
  let C : ClosedSubgroup Γ := ⟨U.toSubgroup, U.isClosed⟩
  have hFix : L.fixingSubgroup = U.toSubgroup := InfiniteGalois.fixingSubgroup_fixedField C
  have hFinite : FiniteDimensional K L :=
    (InfiniteGalois.isOpen_iff_finite L).mp (by rw [hFix]; exact U.isOpen)
  have hMem : ζ ∈ L :=
    (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ => hFixed ⟨σ, hσ⟩
  let ζL : L := ⟨ζ, hMem⟩
  have hζL : IsPrimitiveRoot ζL p :=
    IsPrimitiveRoot.of_map_of_injective (f := L.subtype) hζ Subtype.val_injective
  exact ⟨hFinite, hFix, ζL, hζL, rfl⟩

end JannsenWingberg.Arithmetic
