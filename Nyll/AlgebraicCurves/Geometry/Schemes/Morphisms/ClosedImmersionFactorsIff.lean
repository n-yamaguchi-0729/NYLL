/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Tactic.Choose
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.ClosedImmersionCompEqIffIdealEqBot
public import Nyll.SchemeTheory.RingTheory.Localization.IdealIffMapEqBotAway

/-! # Recognizing a closed condition on affine points

Equations over one point can be transported to any extension ring.
Testing on the quotient by a second system of equations proves uniqueness.
Thus any choice of local equations on a principal cover gives the same
functorial ideal after descent.
-/

open CategoryTheory

namespace AlgebraicGeometry

universe u

section

variable {H : Scheme.{u}}
    (Q : ∀ (A : Type u) [CommRing A], (Spec (.of A) ⟶ H) → Prop)
    {R : Type u} [CommRing R] {s : Spec (.of R) ⟶ H} {J K : Ideal R}

private def EquationsAt (u : Spec (.of R) ⟶ H) (L : Ideal R) : Prop :=
  ∀ (B : Type u) [CommRing B] (g : R →+* B),
    Q B (Spec.map (CommRingCat.ofHom g) ≫ u) ↔ L.map g = ⊥

private theorem extend_equations (h : EquationsAt Q s J) {B : Type u} [CommRing B]
    (g : R →+* B) : EquationsAt Q (Spec.map (CommRingCat.ofHom g) ≫ s) (J.map g) := by
  intro C _ f
  rw [Ideal.map_map, ← h C (f.comp g), CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

private theorem compare_equations (h : EquationsAt Q s J) (k : EquationsAt Q s K) : J ≤ K := by
  have test := k _ (Ideal.Quotient.mk K)
  rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker] at test
  have vanish := (h _ (Ideal.Quotient.mk K)).mp (test.mpr le_rfl)
  rwa [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker] at vanish

private theorem local_equations
    (charts : ∀ U : H.affineOpens, ∃ L : Ideal Γ(H, U), EquationsAt Q U.property.fromSpec L)
    (u : Spec (.of R) ⟶ H) (x : PrimeSpectrum R) :
    ∃ r : R, ∃ L : Ideal (Localization.Away r), x ∈ PrimeSpectrum.basicOpen r ∧
      EquationsAt Q (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))) ≫ u) L := by
  obtain ⟨U, aff, mem, _⟩ :=
    exists_isAffineOpen_mem_and_subset (X := H) (x := u x) (U := ⊤) trivial
  obtain ⟨_, ⟨r, rfl⟩, at_x, sub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show x ∈ u.base ⁻¹' (U : Set H) from mem) (U.isOpen.preimage u.base.hom.continuous)
  let b := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))
  have range : Set.range (b ≫ u) ⊆ Set.range aff.fromSpec := by
    rw [aff.range_fromSpec]
    rintro _ ⟨z, rfl⟩
    refine sub (show b z ∈ (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) from ?_)
    rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away r) r]
    exact ⟨z, rfl⟩
  let w := IsOpenImmersion.lift aff.fromSpec (b ≫ u) range
  obtain ⟨L, hL⟩ := charts ⟨U, aff⟩
  have res := extend_equations Q hL (Spec.preimage w).hom
  rw [CommRingCat.ofHom_hom, Spec.map_preimage] at res
  have fac : w ≫ aff.fromSpec = b ≫ u := IsOpenImmersion.lift_fac _ _ _
  rw [fac] at res
  exact ⟨r, _, at_x, res⟩

end

/-- Equations on arbitrary test spectra already suffice for closed
representability. Testing on quotient rings forces functoriality. -/
public theorem exists_closed_of_affine_tests (H : Scheme.{u})
    (Q : ∀ (A : Type u) [CommRing A], (Spec (.of A) ⟶ H) → Prop)
    (equations : ∀ (R : Type u) [CommRing R] (u : Spec (.of R) ⟶ H),
      ∃ J : Ideal R, ∀ (B : Type u) [CommRing B] (g : R →+* B),
        Q B (Spec.map (CommRingCat.ofHom g) ≫ u) ↔ J.map g = ⊥) :
    ∃ (C : Scheme.{u}) (ι : C ⟶ H), IsClosedImmersion ι ∧
      ∀ (A : Type u) [CommRing A] (u : Spec (.of A) ⟶ H),
        (∃ v : Spec (.of A) ⟶ C, v ≫ ι = u) ↔ Q A u := by
  classical
  choose J test using equations
  have natural (R B : Type u) [CommRing R] [CommRing B] (g : R →+* B) (u : Spec (.of R) ⟶ H) :
      J B (Spec.map (CommRingCat.ofHom g) ≫ u) = (J R u).map g := by
    let v := Spec.map (CommRingCat.ofHom g) ≫ u
    have left : EquationsAt Q v (J B v) := test B v
    have start : EquationsAt Q u (J R u) := test R u
    have right := extend_equations Q start g
    exact le_antisymm (compare_equations Q left right) (compare_equations Q right left)
  obtain ⟨C, i, closed, factor⟩ :=
    Scheme.exists_isClosedImmersion_forall_exists_comp_eq_iff_ideal_eq_bot H J natural
  refine ⟨C, i, closed, fun A _ u => (factor A u).trans ?_⟩
  simpa only [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp, Ideal.map_id] using
    (test A u A (RingHom.id A)).symm

public theorem exists_isClosedImmersion_forall_factors_iff_of_idealCut
    (H : Scheme.{u})
    (Q : ∀ (A : Type u) [CommRing A], (Spec (CommRingCat.of A) ⟶ H) → Prop)
    (hQmap : ∀ (A A' : Type u) [CommRing A] [CommRing A'] (φ : A →+* A') (u : Spec (CommRingCat.of
      A) ⟶ H),
      Q A u → Q A' (Spec.map (CommRingCat.ofHom φ) ≫ u))
    (hQloc : ∀ (A : Type u) [CommRing A] (u : Spec (CommRingCat.of A) ⟶ H) (ι : Type u) (r : ι → A),
      Ideal.span (Set.range r) = ⊤ →
      (∀ i, Q (Localization.Away (r i))
        (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (r i)))) ≫ u)) → Q A u)
    (hQcut : ∀ (U : H.Opens) (_hU : IsAffineOpen U) (B : Type u) [CommRing B]
      (e : Spec (CommRingCat.of B) ≅ (U : Scheme.{u})),
      ∃ J : Ideal B, ∀ (A : Type u) [CommRing A] (φ : B →+* A),
        Q A (Spec.map (CommRingCat.ofHom φ) ≫ e.hom ≫ U.ι) ↔ Ideal.map φ J = ⊥) :
    ∃ (C : Scheme.{u}) (ι : C ⟶ H), IsClosedImmersion ι ∧
      ∀ (A : Type u) [CommRing A] (u : Spec (CommRingCat.of A) ⟶ H),
        (∃ v : Spec (CommRingCat.of A) ⟶ C, v ≫ ι = u) ↔ Q A u := by
  classical
  have charts (U : H.affineOpens) : ∃ J : Ideal Γ(H, U), EquationsAt Q U.property.fromSpec J := by
    obtain ⟨J, h⟩ := hQcut U.val U.property Γ(H, U) U.property.isoSpec.symm
    refine ⟨J, fun B _ g => ?_⟩
    exact h B g
  have equations (R : Type u) [CommRing R] (u : Spec (.of R) ⟶ H) :
      ∃ J : Ideal R, EquationsAt Q u J := by
    choose r L mem valid using local_equations Q charts u
    have span : Ideal.span (Set.range r) = ⊤ :=
      PrimeSpectrum.iSup_basicOpen_eq_top_iff.mp
        (top_le_iff.mp fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, mem x⟩)
    refine Ideal.exists_forall_iff_map_eq_bot_of_forall_away R
      (fun B _ g => Q B (Spec.map (CommRingCat.ofHom g) ≫ u)) ?_ ?_ _ r span L ?_
    · intro B C _ _ f g h
      simpa only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc] using
        hQmap B C f _ h
    · intro B _ g κ t ht localTest
      apply hQloc B _ κ t ht
      intro i
      simpa only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc] using localTest i
    · intro x B _ g
      simpa only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc] using valid x B g
  exact exists_closed_of_affine_tests H Q equations

end AlgebraicGeometry
