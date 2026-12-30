/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.Prosolvable.FixedFields
public import Nyll.GaloisCohomology.HilbertianFields.Diamond.Consequences.Weissauer
public import Nyll.GaloisCohomology.HilbertianFields.Galois.Symmetric.Quotient

/-!
# Nonsolvability over Hilbertian fields and their Galois extensions

A Hilbertian field has a nonsolvable finite Galois quotient. If an
intermediate field is contained in a proper Galois subextension of the
separable closure, Weissauer's theorem gives it a finite Hilbertian
extension. The corresponding subgroup rules out prosolvability already
over the original intermediate field.
-/

@[expose] public section

namespace HilbertianFields

open IntermediateField ProCGroups.ProC ProCGroups.FiniteGroupClass

variable {K : Type*} [Field K]

/-- **Fried–Jarden, Lemma 19.2.5**, prosolvability assertion.
The absolute Galois group of a Hilbertian field is not prosolvable. -/
theorem IsHilbertian.not_prosolvable (hK : IsHilbertian K) (Ω : Type*)
    [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] :
    ¬ HasOpenNormalBasisInClass solvable Gal(Ω/K) := by
  let : TopologicalSpace (Equiv.Perm (Fin 5)) := ⊥
  have : DiscreteTopology (Equiv.Perm (Fin 5)) := ⟨rfl⟩
  obtain ⟨f, hf⟩ := hK.exists_surjective_perm Ω (Fin 5)
  exact fun hs ↦ Equiv.Perm.not_isSolvable_fin_5 (solvable_of_discrete_quotient hs f hf)

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

/-- An intermediate field with prosolvable absolute Galois group lies
in no proper Galois intermediate extension of a Hilbertian base. -/
theorem IsHilbertian.eq_top_of_prosolvable (hK : IsHilbertian K)
    {M N : IntermediateField K Ω} [IsGalois K N] (hle : M ≤ N)
    (hs : HasOpenNormalBasisInClass solvable Gal(Ω/M)) : N = ⊤ := by
  apply top_unique
  intro x _
  by_contra hx
  have hf := hK.weissauer_adjoin M N hle hx
  have : IsSepClosure M⟮x⟯ Ω :=
    ⟨IsSepClosure.sep_closed K, Algebra.isSeparable_tower_top_of_isSeparable M M⟮x⟯ Ω⟩
  exact hf.not_prosolvable Ω (prosolvable_over_intermediateField hs M⟮x⟯)

/-- **Fried–Jarden, Proposition 19.2.6**, prosolvability assertion.
A Galois extension of a Hilbertian field strictly smaller than the
separable closure has non-prosolvable absolute Galois group. -/
theorem IsHilbertian.not_prosolvable_of_isGalois (hK : IsHilbertian K)
    {N : IntermediateField K Ω} [IsGalois K N] (hn : N ≠ ⊤) :
    ¬ HasOpenNormalBasisInClass solvable Gal(Ω/N) :=
  fun hs ↦ hn (hK.eq_top_of_prosolvable le_rfl hs)

/-- **Fried–Jarden, §19.2, Exercise 1.** If a separable algebraic
extension of a Hilbertian field has prosolvable absolute Galois group,
its normal closure is the entire separable closure. -/
theorem IsHilbertian.normalClosure_eq_top_of_prosolvable (hK : IsHilbertian K)
    {M : IntermediateField K Ω} (hs : HasOpenNormalBasisInClass solvable Gal(Ω/M)) :
    normalClosure K M Ω = ⊤ :=
  hK.eq_top_of_prosolvable M.le_normalClosure hs

end HilbertianFields
