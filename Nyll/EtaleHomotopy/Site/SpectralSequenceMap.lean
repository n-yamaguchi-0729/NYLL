/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.StageHom

/-!
# Maps of spectral sequences from maps of exact couples

A map of couples gives a morphism in Mathlib's category of spectral
sequences. Equality of maps can be checked on the first page alone.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy

noncomputable section

open HomologicalComplex

/-- A morphism of spectral sequences is determined by its initial page. -/
theorem spectralSequence_hom_ext {A : Type*} [Category* A] [Abelian A]
    {ι : Type*} {c : ℤ → ComplexShape ι} {r₀ : ℤ} {S T : SpectralSequence A c r₀}
    {f g : S ⟶ T} (h : f.hom r₀ = g.hom r₀) : f = g := by
  apply SpectralSequence.hom_ext
  intro r hr
  obtain ⟨n, hn⟩ : ∃ n : ℕ, r = r₀ + n := ⟨(r - r₀).toNat, by omega⟩
  induction n generalizing r with
  | zero =>
    have : r = r₀ := by omega
    clear hn
    subst r
    exact h
  | succ n ih =>
    apply HomologicalComplex.hom_ext
    intro x
    have hi := ih (r₀ + n) (by omega) rfl
    rw [← cancel_epi (S.iso (r₀ + n) r x).hom, ← f.comm (r₀ + n) r x, ← g.comm (r₀ + n) r x, hi]

namespace ExactCouple.Hom

variable {C C' : ExactCouple.{u} 1} (f : Hom C C')

/-- The morphism of spectral sequences induced by a map of exact couples. -/
def spectralMap : C.spectralSequence ⟶ C'.spectralSequence where
  hom r h := (f.stage r h).pageMap
  comm r r' x hrs hr := by
    subst r'
    rw [f.stage_succ r hr]
    exact (f.stage r hr).derived.cast_comm (C.stage_succ r hr).symm
      (C'.stage_succ r hr).symm x

/-- The induced morphism restricts to the original map of first pages. -/
theorem spectralMap_one : f.spectralMap.hom 1 = f.pageMap := rfl

end ExactCouple.Hom

end

end EtaleHomotopy
