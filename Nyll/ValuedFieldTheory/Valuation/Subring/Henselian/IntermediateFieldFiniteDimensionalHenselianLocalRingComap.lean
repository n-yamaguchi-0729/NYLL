/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Valuation.LocalSubring

public import Nyll.SchemeTheory.RingTheory.Henselian.IsIntegral
public import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.DVRAlgebraMapMemFinite
import Nyll.ValuedFieldTheory.Valuation.Henselian.AlgebraicIntegralClosure
import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening
import StacksFrontier.RingTheory.Valuation.Criteria

/-!
# Finite Henselian layers through a prescribed finite subset

Krull–Akizuki gives Noetherianity before any distinction between a field
and a DVR. For a proper valuation the finite layer is integral, hence
Henselian. All maps to and from the layer are restrictions of the original
field maps.
-/

@[expose] public section

namespace ValuationSubring

universe u

private theorem finite_layer_properties
    {R K E : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [HenselianLocalRing R]
    [Ring.KrullDimLE 1 R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Field E] [Algebra R E] [Algebra K E] [IsScalarTower R K E] [FiniteDimensional K E]
    (V : ValuationSubring E) (h : ∀ a : R, algebraMap R E a ∈ V) :
    IsNoetherianRing V ∧ HenselianLocalRing V ∧ (V ≠ ⊤ → IsDiscreteValuationRing V) := by
  have hn : IsNoetherianRing V :=
    (Subalgebra.isNoetherianRing_and_dimensionLEOne_of_isFractionRing_of_finite (K := K)
      (⟨V.toSubring.toSubsemiring, h⟩ : Subalgebra R E)).1
  refine ⟨hn, ?_, V.isDiscreteValuationRing_of_algebraMap_mem_of_finite (K := K) h⟩
  rcases (valuation_ring_noetherian_iff_dvr_or_field V).mp hn with hd | hf
  · have hv : V ≠ ⊤ := by
      intro he
      apply IsDiscreteValuationRing.not_isField V
      apply (IsFractionRing.surjective_iff_isField (R := V) (K := E)).mp
      exact fun x ↦ ⟨⟨x, by rw [he]; exact mem_top _⟩, rfl⟩
    let : Algebra R V := ((algebraMap R E).codRestrict V h).toAlgebra
    have : IsScalarTower R V E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : Algebra.IsIntegral R V := ⟨fun x ↦ IsIntegral.tower_bot
      (A := V) (B := E) V.subtype_injective
      (V.isIntegral_of_mem_of_henselian_noetherian (K := K) h hv x x.property)⟩
    exact HenselianLocalRing.of_isIntegral_of_isLocalRing (R := R)
  · let : Field V := hf.toField
    exact inferInstance

theorem exists_intermediateField_finiteDimensional_henselianLocalRing_comap_of_henselianLocalRing
    {L : Type u} [Field L] [IsAlgClosed L] (A : ValuationSubring L)
    (A₀ : Type u) [CommRing A₀] [IsNoetherianRing A₀] [HenselianLocalRing A₀] [IsDomain A₀]
    (hdim : Ring.KrullDimLE 1 A₀)
    (ι : A₀ →+* A) [IsLocalHom ι] (hι : Function.Injective ι)
    (K₀ : Subfield L)
    (hrange : Set.range (fun a : A₀ => ((ι a : A) : L)) = (A : Set L) ∩ (K₀ : Set L))
    [Algebra.IsAlgebraic K₀ L]
    (hres : Function.Surjective ((IsLocalRing.residue A).comp ι))
    (Λ : Finset L) :
    ∃ (K₁ : IntermediateField K₀ L) (_ : FiniteDimensional K₀ K₁),
      (↑Λ : Set L) ⊆ (K₁ : Set L) ∧
      ∃ (_ : IsNoetherianRing ↥(A.comap (algebraMap K₁ L)))
        (_ : HenselianLocalRing ↥(A.comap (algebraMap K₁ L)))
        (j : A₀ →+* ↥(A.comap (algebraMap K₁ L))) (ι₁ : ↥(A.comap (algebraMap K₁ L)) →+* A)
        (_ : IsLocalHom j) (_ : IsLocalHom ι₁),
        Function.Injective ι₁ ∧ ι₁.comp j = ι ∧
        Function.Surjective ((IsLocalRing.residue A).comp ι₁) ∧
        (∀ x : ↥(A.comap (algebraMap K₁ L)), ((ι₁ x : A) : L) = algebraMap K₁ L (x : K₁)) ∧
        (A ≠ ⊤ → IsDiscreteValuationRing ↥(A.comap (algebraMap K₁ L))) := by
  have : Ring.KrullDimLE 1 A₀ := hdim
  let f := A.subtype.comp ι
  have hr : Set.range f = (A : Set L) ∩ (K₀ : Set L) := hrange
  let g : A₀ →+* K₀ := f.codRestrict K₀ fun a ↦ (hr.le ⟨a, rfl⟩).2
  let : Algebra A₀ K₀ := g.toAlgebra
  have : IsFractionRing A₀ K₀ := by
    have lift (x : K₀) (hx : (x : L) ∈ A) : ∃ a : A₀, x = g a := by
      obtain ⟨a, ha⟩ := (hr.ge ⟨hx, x.property⟩ : (x : L) ∈ Set.range f)
      exact ⟨a, Subtype.ext ha.symm⟩
    apply isFractionRing_of_exists_eq_algebraMap_or_inv_eq_algebraMap_of_injective
    · intro x
      rcases A.mem_or_inv_mem (x : L) with hx | hx
      · obtain ⟨a, ha⟩ := lift x hx
        exact ⟨a, Or.inl ha⟩
      · obtain ⟨a, ha⟩ := lift x⁻¹ hx
        exact ⟨a, Or.inr ha⟩
    · exact fun _ _ he ↦ hι (Subtype.ext (congrArg ((↑) : K₀ → L) he))
  let E := IntermediateField.adjoin K₀ (Λ : Set L)
  have fin : FiniteDimensional K₀ E :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  let : Algebra A₀ E := ((algebraMap K₀ E).comp g).toAlgebra
  have : IsScalarTower A₀ K₀ E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let V := A.comap (algebraMap E L)
  have inside (a : A₀) : algebraMap A₀ E a ∈ V := (ι a).property
  let j := (algebraMap A₀ E).codRestrict V inside
  let u := A.comapHom (algebraMap E L)
  have factor : u.comp j = ι := RingHom.ext fun _ ↦ Subtype.ext rfl
  have : IsLocalHom (u.comp j) := factor.symm ▸ ‹IsLocalHom ι›
  have hu : IsLocalHom u := A.isLocalHom_comapHom _
  have inj : Function.Injective u :=
    fun x y he ↦ Subtype.ext ((algebraMap E L).injective (congrArg A.subtype he))
  have onto : Function.Surjective ((IsLocalRing.residue A).comp u) := by
    intro r
    obtain ⟨a, ha⟩ := hres r
    exact ⟨j a, ha⟩
  obtain ⟨hn, hh, hd⟩ := finite_layer_properties (K := K₀) V inside
  refine ⟨E, fin, IntermediateField.subset_adjoin K₀ _, hn, hh, j, u,
    isLocalHom_of_comp j u, hu, inj, factor, onto, fun _ ↦ rfl, fun hA ↦ hd ?_⟩
  have : Algebra.IsAlgebraic E L := Algebra.IsAlgebraic.tower_top (K := K₀) E
  exact fun h ↦ hA (A.eq_top_of_comap_eq_top (K := E) h)

end ValuationSubring
