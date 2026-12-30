/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Morphisms.ProperHenselianClosedRestriction
public import Nyll.SchemeTheory.Topology.SpectralClosedRestriction
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Clopen lifting from the closed fibre over an arbitrary Henselian local ring

The scheme-theoretic closed fibre is identified with its actual closed subset
in the proper total space. The spectral closed-restriction theorem then lifts
each clopen subset. No Noetherian hypothesis is required.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

universe u

/-- A closed point presented by any field has image the unique closed point. -/
lemma range_closed_immersion_field_local
    {R : Type u} [CommRing R] [IsLocalRing R] {K : Type u} [Field K]
    (q : Spec (.of K) ⟶ Spec (.of R)) [IsClosedImmersion q] :
    Set.range q = {IsLocalRing.closedPoint R} := by
  have h : IsLocalRing.closedPoint R ∈ Set.range q :=
    (IsLocalRing.specializes_closedPoint (q (IsLocalRing.closedPoint K))).mem_closed
      q.isClosedEmbedding.isClosed_range ⟨_, rfl⟩
  obtain ⟨x, hx⟩ := h
  exact Set.Subset.antisymm (by
    rintro _ ⟨y, rfl⟩
    exact (congrArg q (Subsingleton.elim y x)).trans hx)
    (Set.singleton_subset_iff.mpr ⟨x, hx⟩)

/-- Lift a clopen subset through any field presentation of the closed point. -/
theorem exists_isClopen_preimage_of_isProper_of_henselianLocalRing
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f]
    {K : Type u} [Field K] (q : Spec (.of K) ⟶ Spec (.of R)) [IsClosedImmersion q]
    (V : Set ↥(pullback f q)) (hV : IsClopen V) :
    ∃ U : Set X, IsClopen U ∧ pullback.fst f q ⁻¹' U = V := by
  let p := pullback.fst f q
  have hrange : Set.range p = f ⁻¹' {IsLocalRing.closedPoint R} := by
    rw [Scheme.Pullback.range_fst, range_closed_immersion_field_local q]
  let e : ↥(pullback f q) ≃ₜ (f ⁻¹' {IsLocalRing.closedPoint R}) :=
    p.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  let W : Clopens (f ⁻¹' {IsLocalRing.closedPoint R}) :=
    ⟨e.symm ⁻¹' V, hV.preimage e.symm.continuous⟩
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have : SpectralSpace X := {}
  obtain ⟨U, hU⟩ := (SchemeTheory.clopen_restriction_bijective
    ((IsLocalRing.isClosed_singleton_closedPoint (R := R)).preimage f.continuous)
    (isConnected_closedFiber_inter_closure f)).surjective W
  refine ⟨U, U.isClopen, ?_⟩
  ext x
  have hx := Iff.of_eq (congrArg (fun C : Clopens (f ⁻¹' {IsLocalRing.closedPoint R}) =>
    e x ∈ C) hU)
  change p x ∈ U ↔ e.symm (e x) ∈ V at hx
  rw [e.symm_apply_apply] at hx
  exact hx

/-- Every clopen subset of the scheme-theoretic closed fibre of a proper
scheme over a Henselian local ring extends to a clopen subset of that scheme. -/
theorem exists_isClopen_closedFiber_preimage_eq_of_isProper_of_henselianLocalRing
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f]
    (V : Set ↥(pullback f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))))
    (hV : IsClopen V) :
    ∃ U : Set X, IsClopen U ∧
      pullback.fst f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) ⁻¹' U = V := by
  let q := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  have : IsClosedImmersion q :=
    IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
  exact exists_isClopen_preimage_of_isProper_of_henselianLocalRing f q V hV

/-- The Noetherian case follows from the unrestricted Henselian lifting theorem. -/
theorem exists_isClopen_preimage_eq_of_isProper_of_henselianLocalRing
    {A : Type u} [CommRing A] [IsNoetherianRing A] [HenselianLocalRing A]
    {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of A)) [IsProper q]
    {K : Type u} [Field K] (ι : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A))
    [IsClosedImmersion ι]
    (V₀ : Set ↥(pullback q ι)) (hV₀ : IsClopen V₀) :
    ∃ V : Set P, IsClopen V ∧ pullback.fst q ι ⁻¹' V = V₀ :=
  exists_isClopen_preimage_of_isProper_of_henselianLocalRing q ι V₀ hV₀

end AlgebraicGeometry
