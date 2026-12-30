/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Nyll.AbelianVarieties.NeronModels.Endomorphisms
public import Nyll.SchemeTheory.BaseChange.SchemeHomOver
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-! # Specialization of endomorphisms

Extend a generic endomorphism using the Néron property and then change base.
For a closed fibre this computes the restriction of any integral extension.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace NeronSpecialFibreInfra

section
variable (R : Type u) [CommRing R] (m : Ideal R)

/-- The closed immersion of the spectrum of the residue field. -/
def specClosedFibreInclusion : Spec (CommRingCat.of (R ⧸ m)) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ m)))

@[simp]
theorem specClosedFibreInclusion_eq :
    specClosedFibreInclusion R m = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m)) :=
  by rw [specClosedFibreInclusion, Ideal.Quotient.algebraMap_eq]

theorem isClosedImmersion_specClosedFibreInclusion :
    IsClosedImmersion (specClosedFibreInclusion R m) :=
  by
    rw [specClosedFibreInclusion_eq]
    exact IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (Ideal.Quotient.mk m))
      Ideal.Quotient.mk_surjective

end

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]
  [IsDedekindDomain R] [IsFractionRing R K] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)}

section
variable (h : NeronModelPropertyBundle R K f) {S : Scheme.{u}} (c : S ⟶ Spec (.of R))

/-- Extend over the model, then pull back along the given map of bases. -/
def specializeAlong :=
  fibreRestrictAlong c f f ∘ h.endExtensionEquiv.symm

theorem specializeAlong_id :
    specializeAlong h c (schemeHomOverId (pullback.snd f (specGenericFibreInclusion R K))) =
      schemeHomOverId (pullback.snd f c) := by
  change fibreRestrictAlong c f f
    (h.endExtensionEquiv.symm (schemeHomOverId _)) = _
  rw [h.endExtensionEquiv_symm_id]
  exact fibreRestrictAlong_schemeHomOverId c f

theorem specializeAlong_comp
    (v w : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K))) :
    specializeAlong h c (schemeHomOverComp v w) =
      schemeHomOverComp (specializeAlong h c v) (specializeAlong h c w) := by
  simp only [specializeAlong, Function.comp_apply, h.endExtensionEquiv_symm_comp,
    fibreRestrictAlong_schemeHomOverComp]

end

theorem neronSpecialFibreTransfer_eq_of_restrict (h : NeronModelPropertyBundle R K f)
    (m : Ideal R) {Φ : SchemeHomOver f f}
    {v : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K))}
    (hΦ : genericFibreRestrict R K f f Φ = v) :
    specializeAlong h (specClosedFibreInclusion R m) v =
      fibreRestrictAlong (specClosedFibreInclusion R m) f f Φ :=
  by
    subst v
    exact congrArg (fibreRestrictAlong (specClosedFibreInclusion R m) f f)
      (h.endExtensionEquiv_symm_restrict Φ)

theorem specialFibreRestrict_congr_genericFibre (h : NeronModelPropertyBundle R K f)
    (m : Ideal R) {Φ Ψ : SchemeHomOver f f}
    (hΦΨ : genericFibreRestrict R K f f Φ = genericFibreRestrict R K f f Ψ) :
    fibreRestrictAlong (specClosedFibreInclusion R m) f f Φ =
      fibreRestrictAlong (specClosedFibreInclusion R m) f f Ψ :=
  congrArg (fibreRestrictAlong (specClosedFibreInclusion R m) f f)
    (h.endRestrict_bijective.injective hΦΨ)

theorem exists_neronExtension_specialFibreRestrict (h : NeronModelPropertyBundle R K f)
    (m : Ideal R)
    (v : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K))) :
    ∃ Φ : SchemeHomOver f f, genericFibreRestrict R K f f Φ = v ∧
      fibreRestrictAlong (specClosedFibreInclusion R m) f f Φ =
        specializeAlong h (specClosedFibreInclusion R m) v :=
  by
    obtain ⟨a, ha, _⟩ := h.existsUnique_endExtension v
    exact ⟨a, ha, (neronSpecialFibreTransfer_eq_of_restrict h m ha).symm⟩

end NeronSpecialFibreInfra
