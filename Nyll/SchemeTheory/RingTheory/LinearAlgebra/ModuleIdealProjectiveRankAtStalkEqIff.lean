/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Flat.LocallyFree

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import StacksFrontier.RingTheory.Fitting.Rank

/-!
# Fitting ideal for projectivity of constant rank

If the fibre dimensions of a finite module are at most `r`, its base change is projective of
constant rank `r` precisely where the preceding Fitting ideal vanishes.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

private theorem exists_prime_over_away {R : Type u} [CommRing R]
    (p : PrimeSpectrum R) {a : R} (ha : a ∉ p.asIdeal) :
    ∃ q : PrimeSpectrum (Localization.Away a),
      PrimeSpectrum.comap (algebraMap R (Localization.Away a)) q = p := by
  change p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away a)))
  rw [PrimeSpectrum.localization_away_comap_range (Localization.Away a) a]
  exact (PrimeSpectrum.mem_basicOpen a p).2 ha

private theorem isFiniteLocallyFreeOfRank_iff_projective_rank
    {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (r : ℕ) :
    Module.IsFiniteLocallyFreeOfRank R M r ↔
      Module.Projective R M ∧ ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = r := by
  classical
  constructor
  · rintro ⟨ι, f, hspan, hbasis⟩
    have hfree : ∀ a ∈ Set.range f, Module.Free (Localization.Away a) (LocalizedModule.Away a M) ∧
        Module.Finite (Localization.Away a) (LocalizedModule.Away a M) := by
      rintro a ⟨i, rfl⟩
      exact ⟨Module.Free.of_basis (hbasis i).some, Module.Finite.of_basis (hbasis i).some⟩
    have crit := (Module.finite_projective_tfae R M).out 7 2
    have proj := crit.mp
      ⟨Set.range f, hspan, hfree⟩
    have := proj.2
    refine ⟨proj.2, ?_⟩
    intro p
    have hnot : ¬ Set.range f ⊆ (p.asIdeal : Set R) := by
      rw [← Ideal.span_le, hspan, top_le_iff]
      exact p.isPrime.ne_top
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Set.not_subset.mp hnot
    obtain ⟨q, hq⟩ := exists_prime_over_away p hi
    have : Nontrivial (Localization.Away (f i)) := q.nontrivial
    have : Module.Free (Localization.Away (f i)) (LocalizedModule.Away (f i) M) :=
      Module.Free.of_basis (hbasis i).some
    rw [← hq, ← Module.rankAtStalk_isBaseChange (LocalizedModule.isBaseChange (.powers (f i)) M) q,
      Module.rankAtStalk_eq_finrank_of_free]
    exact (Module.finrank_eq_card_basis (hbasis i).some).trans (Fintype.card_fin r)
  · rintro ⟨hproj, hrank⟩
    have : Module.Projective R M := hproj
    have hchart (p : PrimeSpectrum R) : ∃ a : R, a ∉ p.asIdeal ∧
        Nonempty (Module.Basis (Fin r) (Localization.Away a) (LocalizedModule.Away a M)) := by
      obtain ⟨a, ha, hfree⟩ :=
        Module.Free.away_of_finite_of_flat_of_rankAtStalk_constant M p.asIdeal
          (fun q _ => by rw [hrank, hrank])
      obtain ⟨q, hq⟩ := exists_prime_over_away p ha
      have : Nontrivial (Localization.Away a) := q.nontrivial
      have : Module.Free (Localization.Away a) (LocalizedModule.Away a M) := hfree
      have hfin := Module.rankAtStalk_isBaseChange (LocalizedModule.isBaseChange (.powers a) M) q
      rw [hq, hrank p, Module.rankAtStalk_eq_finrank_of_free] at hfin
      exact ⟨a, ha, ⟨(Module.finBasis _ _).reindex (finCongr hfin)⟩⟩
    choose a ha hb using hchart
    refine ⟨PrimeSpectrum R, a, ?_, hb⟩
    by_contra hspan
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hspan
    exact ha ⟨m, hm.isPrime⟩ (hle (Ideal.subset_span ⟨⟨m, hm.isPrime⟩, rfl⟩))

/-- The vanishing ideal for projective base changes with constant rank. -/
theorem Module.exists_ideal_forall_projective_and_rankAtStalk_eq_iff
    (A : Type u) [CommRing A] (M : Type v) [AddCommGroup M] [Module A M] [Module.Finite A M] (r : ℕ)
    (hr : ∀ p : PrimeSpectrum A,
      Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[A] M) ≤ r) :
    ∃ 𝔞 : Ideal A, ∀ (B : Type w) [CommRing B] [Algebra A B],
      (Module.Projective B (B ⊗[A] M) ∧ ∀ q : PrimeSpectrum B, Module.rankAtStalk (B ⊗[A] M) q = r)
        ↔
        ∀ a ∈ 𝔞, algebraMap A B a = 0 := by
  have htop : fittingIdeal (R := A) (M := M) (r : ℤ) = ⊤ := by
    by_contra hne
    obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ hne
    have : p.IsPrime := hp.isPrime
    have hn :=
      ((fittingIdeal_local_generation_tfae (M := M) r p).out 2 1).mp (hr ⟨p, inferInstance⟩)
    exact hn hle
  refine ⟨fittingIdeal (R := A) (M := M) ((r : ℤ) - 1), fun B _ _ => ?_⟩
  have hmap (k : ℤ) : fittingIdeal (R := B) (M := B ⊗[A] M) k =
      Ideal.map (algebraMap A B) (fittingIdeal (R := A) (M := M) k) := by
    rcases lt_or_ge k 0 with hk | hk
    · rw [fittingIdeal_eq_bot_of_lt_zero hk, fittingIdeal_eq_bot_of_lt_zero hk, Ideal.map_bot]
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      exact (fittingIdeal_basic_properties.{u, v, u, w} (M := M)).2.2.1 B j
  have crit := (finiteLocallyFreeOfRank_fittingIdeal_tfae (R := B) (M := B ⊗[A] M) r).out 1 2
  rw [← isFiniteLocallyFreeOfRank_iff_projective_rank (R := B) (M := B ⊗[A] M) r,
    crit,
    hmap ((r : ℤ) - 1), hmap (r : ℤ), htop, Ideal.map_top, Ideal.map_eq_bot_iff_le_ker]
  exact and_iff_left rfl
