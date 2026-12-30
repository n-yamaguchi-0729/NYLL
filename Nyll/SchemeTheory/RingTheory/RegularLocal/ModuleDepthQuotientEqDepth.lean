/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Localization.LocalAlgebra
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
Module depth is unchanged when the scalar action factors through a quotient.
-/

@[expose] public section

open IsLocalRing RingTheory in
theorem Module.depth_quotient_eq_depth
    {R : Type*} [CommRing R] [IsLocalRing R] (I : Ideal R) [IsLocalRing (R ⧸ I)]
    (N : Type*) [AddCommGroup N] [Module R N] [Module (R ⧸ I) N] [IsScalarTower R (R ⧸ I) N] :
    Module.localDepth (R ⧸ I) N = Module.localDepth R N := by
  let f := algebraMap R (R ⧸ I)
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  let : IsLocalHom f := IsLocalHom.of_surjective f hf
  have hmax (r : R) : f r ∈ maximalIdeal (R ⧸ I) ↔ r ∈ maximalIdeal R := by
    rw [← Ideal.mem_comap, IsLocalRing.maximalIdeal_comap f]
  have hmem (s : List R) :
      (∀ a ∈ s.map f, a ∈ maximalIdeal (R ⧸ I)) ↔ ∀ r ∈ s, r ∈ maximalIdeal R := by
    simp only [List.forall_mem_map, hmax]
  have hreg (s : List R) :
      Sequence.IsWeaklyRegular N (s.map f) ↔ Sequence.IsWeaklyRegular N s :=
    Sequence.isWeaklyRegular_map_algebraMap_iff (R ⧸ I) N s
  rw [Module.localDepth_eq_sSup, Module.localDepth_eq_sSup]
  congr 1
  ext n
  constructor
  · rintro ⟨s, hs, hm, rfl⟩
    obtain ⟨t, rfl⟩ := List.map_surjective_iff.mpr hf s
    exact ⟨t, (hreg t).mp hs, (hmem t).mp hm, by rw [List.length_map]⟩
  · rintro ⟨s, hs, hm, rfl⟩
    exact ⟨s.map f, (hreg s).mpr hs, (hmem s).mpr hm, by rw [List.length_map]⟩
