/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Single.Subextension
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Localization.Integral

/-!
# Compressing generic irreducibility conditions

Adjoin one root of each separable polynomial and choose an integral
primitive element for the resulting finite extension. Its minimal
polynomial tests irreducibility of the whole family after any embedding
of the coefficient domain into a field.
-/

@[expose] public section

namespace HilbertianFields

open IntermediateField Polynomial

variable {R : Type*} [CommRing R] [IsDomain R]
variable {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]

/-- A finite separable extension of the fraction field admits a
primitive element integral over the original domain. -/
theorem exists_integral_primitive (R F E : Type*) [CommRing R] [IsDomain R] [Field F] [Field E]
    [Algebra R F] [IsFractionRing R F] [Algebra R E] [Algebra F E] [IsScalarTower R F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E] :
    ∃ z : E, IsIntegral R z ∧ F⟮z⟯ = ⊤ := by
  obtain ⟨y, hy⟩ := Field.exists_primitive_element F E
  have hiy : IsIntegral F y := Algebra.IsIntegral.isIntegral y
  obtain ⟨c, hc⟩ := hiy.exists_multiple_integral_of_isLocalization (nonZeroDivisors R) y
  refine ⟨_, hc, top_unique ?_⟩
  rw [← hy, adjoin_simple_le_iff]
  have hn : algebraMap R F c.val ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr
      (nonZeroDivisors.ne_zero c.property)
  let L := F⟮c • y⟯
  have hm : c.val • y ∈ L := mem_adjoin_simple_self _ _
  have ht := L.smul_mem (x := (algebraMap R F c.val)⁻¹) hm
  rw [← IsScalarTower.algebraMap_smul F c.val y, inv_smul_smul₀ hn] at ht
  exact ht

/-- One can adjoin a root of each member of a finite family of
separable irreducible polynomials inside the separable closure. -/
theorem exists_finite_field_with_roots {ι : Type*} [Finite ι] (f : ι → F[X])
    (h : ∀ i, Irreducible (f i) ∧ (f i).Separable) :
    ∃ E : IntermediateField F (SeparableClosure F), FiniteDimensional F E ∧
      ∀ i, ∃ x : E, aeval x (f i) = 0 := by
  have hroot (i : ι) : ∃ x : SeparableClosure F, aeval x (f i) = 0 :=
    IsSepClosed.exists_aeval_eq_zero _ _
      (degree_pos_of_ne_zero_of_nonunit (h i).1.ne_zero (h i).1.not_isUnit).ne' (h i).2
  choose x hx using hroot
  let E := IntermediateField.adjoin F (Set.range x)
  refine ⟨E, finiteDimensional_adjoin (fun y _ ↦ Algebra.IsIntegral.isIntegral y), ?_⟩
  intro i
  let y : E := ⟨x i, subset_adjoin F _ (Set.mem_range_self i)⟩
  refine ⟨y, E.val.injective ?_⟩
  exact (aeval_algHom_apply E.val y (f i)).symm.trans ((hx i).trans (map_zero E.val).symm)

omit [IsDomain R] in
private theorem map_map_fraction_lift {A : Type*} [Field A] {j : R →+* A}
    (hj : Function.Injective j) (p : R[X]) :
    (p.map (algebraMap R F)).map (IsFractionRing.lift hj) = p.map j := by
  rw [Polynomial.map_map]
  have he : (IsFractionRing.lift (K := F) hj).comp (algebraMap R F) = j :=
    RingHom.ext (IsFractionRing.lift_algebraMap hj)
  rw [he]

/-- A single monic polynomial whose irreducibility after an embedding
forces that of a given finite separable family. Its degree is at least
the degree of any specified monic member. -/
theorem exists_generic_irreducibility_test [IsIntegrallyClosed R] (F : Type*) [Field F]
    [Algebra R F] [IsFractionRing R F] (s : Finset R[X])
    (hs : ∀ f ∈ s, Irreducible (f.map (algebraMap R F)) ∧
      (f.map (algebraMap R F)).Separable) {g : R[X]} (hg : g ∈ s) (hm : g.Monic) :
    ∃ p : R[X], p.Monic ∧ g.natDegree ≤ p.natDegree ∧
      Irreducible (p.map (algebraMap R F)) ∧ (p.map (algebraMap R F)).Separable ∧
      ∀ (A : Type*) [Field A] (j : R →+* A), Function.Injective j →
        Irreducible (p.map j) → ∀ f ∈ s, Irreducible (f.map j) := by
  obtain ⟨E, hE, he⟩ := exists_finite_field_with_roots
    (fun f : s ↦ f.val.map (algebraMap R F)) (fun f ↦ hs f.val f.property)
  let : Algebra R E := ((algebraMap F E).comp (algebraMap R F)).toAlgebra
  have : IsScalarTower R F E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨y, hy, htop⟩ := exists_integral_primitive R F E
  have hyF : IsIntegral F y := hy.tower_top
  refine ⟨minpoly R y, minpoly.monic hy, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := he ⟨g, hg⟩
    have hx' := minpoly.eq_of_irreducible_of_monic (hs g hg).1 hx (hm.map _)
    rw [← natDegree_map_eq_of_injective (IsFractionRing.injective R F) (p := g),
      hx', ← natDegree_map_eq_of_injective (IsFractionRing.injective R F) (p := minpoly R y),
      ← minpoly.isIntegrallyClosed_eq_field_fractions' F hy, ← adjoin.finrank hyF,
      htop, finrank_top']
    exact minpoly.natDegree_le x
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' F hy]
  refine ⟨minpoly.irreducible hyF, Algebra.IsSeparable.isSeparable F y, ?_⟩
  intro A _ j hj hi f hf
  let : Algebra F A := (IsFractionRing.lift hj).toAlgebra
  have hi' : Irreducible ((minpoly F y).map (algebraMap F A)) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' F hy]
    exact (map_map_fraction_lift (F := F) hj _).symm ▸ hi
  obtain ⟨x, hx⟩ := he ⟨f, hf⟩
  rw [← map_map_fraction_lift (F := F) hj f]
  exact irreducible_map_of_primitive A htop hi' (hs f hf).1 hx

end HilbertianFields
